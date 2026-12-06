module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meisam Mohammady, "Randomized Privacy
   Budget Differential Privacy", arXiv:2209.01468 (v1), https://arxiv.org/abs/2209.01468. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_01468.Basic
public import PaperLib.Analysis.Convex.LogConvex
public import Mathlib.Probability.Moments.MGFAnalytic

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

/-!
# MGF Representation, Linear Combinations, and Pure Differential Privacy

Formalizes Section 4.1 (`Theorem 4.1`, `Theorem 4.2`) and Section 4.3 (`Theorem 4.3`,
`Corollary 4.4`) of Meisam Mohammady, *Randomized Privacy Budget Differential Privacy*
(`arXiv:2209.01468v1`, `main.tex`):

- **MGF derivative, tail CDFs, log-convexity, and injectivity** (Theorem 4.1):
  `randLaplaceDensity_eq_half_deriv_mgf`, `randLaplaceDensity_eq_half_deriv_mgf_of_ne_zero`,
  `randLaplaceMechanism_real_Ioi_eq`, `randLaplaceMechanism_real_Iic_eq`,
  `logConvexOn_randLaplaceDensity`, `logConvexOn_randLaplaceDensity_Iic`,
  `not_logConvexOn_univ_randLaplaceDensity_dirac`, and `randLaplaceMechanism_injective`.
- **MGF of a linear combination of independent random variables** (Theorem 4.2):
  `mgf_linearCombination`.
- **Pure differential privacy of the Randomized DP Laplace mechanism** (Theorem 4.3):
  `randLaplacePrivacyParam`, `randLaplaceMechanism_isPureDP`, and
  `randLaplaceMechanism_isPureDP_of_pos`.
- **Pure differential privacy for linear combinations of independent inverse scales**
  (Corollary 4.4): `combinedRandLaplacePrivacyParam` and
  `randLaplaceMechanism_linearCombination_isPureDP`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_01468

/-- **MGF derivative representation of the mixture density** (Theorem 4.1): whenever $-|w|$ lies
in the interior of `integrableExpSet id ν`, the Randomized DP Laplace density satisfies
$p_\nu(w) = \frac{1}{2} M'_{1/b}(-|w|)$. -/
theorem randLaplaceDensity_eq_half_deriv_mgf {ν : Measure ℝ} {w : ℝ}
    (hw : -|w| ∈ interior (integrableExpSet id ν)) :
    randLaplaceDensity ν w = (1 / 2 : ℝ) * deriv (mgf id ν) (-|w|) := by
  rw [randLaplaceDensity_def, ProbabilityTheory.deriv_mgf hw]
  congr 2 with u; simp [mul_comm]

/-- Corollary of `randLaplaceDensity_eq_half_deriv_mgf`: if $\nu$ is supported on $[0, \infty)$
with $0 \in \mathrm{int}(\mathrm{integrableExpSet}(\mathrm{id}, \nu))$, then
$p_\nu(w) = \frac{1}{2} M'_{1/b}(-|w|)$ for every $w \ne 0$. -/
theorem randLaplaceDensity_eq_half_deriv_mgf_of_ne_zero {ν : Measure ℝ}
    (hnonneg : ∀ᵐ u ∂ν, 0 ≤ u) (h0 : (0 : ℝ) ∈ interior (integrableExpSet id ν))
    {w : ℝ} (hw : w ≠ 0) :
    randLaplaceDensity ν w = (1 / 2 : ℝ) * deriv (mgf id ν) (-|w|) := by
  have hsub : Set.Iic (0 : ℝ) ⊆ integrableExpSet id ν := fun t ht ↦ by
    refine (integrable_of_mem_integrableExpSet (interior_subset h0)).mono' (by fun_prop) ?_
    filter_upwards [hnonneg] with u hu
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), zero_mul, Real.exp_zero, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg ht hu
  refine randLaplaceDensity_eq_half_deriv_mgf (interior_mono hsub ?_)
  rw [interior_Iic]; exact neg_lt_zero.mpr (abs_pos.mpr hw)

private lemma integrable_half_exp_neg_mul {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hpos : ∀ᵐ u ∂ν, 0 < u) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-r * u)) ν := by
  refine (integrable_const (1 / 2 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hpos] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))]
  have hexp_le : Real.exp (-r * u) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  nlinarith

private lemma randLaplaceMechanism_real_tail_eq {D : Type*} (q : D → ℝ) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hpos : ∀ᵐ u ∂ν, 0 < u) {r : ℝ} (hr : 0 ≤ r) (d : D)
    {S : Set ℝ} (hS : MeasurableSet S)
    (hval : ∀ {u : ℝ}, 0 < u →
      (TauCeti.Probability.laplaceMeasure (q d) u⁻¹).real S = (1 / 2 : ℝ) * Real.exp (-r * u)) :
    (randLaplaceMechanism q ν d).real S = (1 / 2 : ℝ) * mgf id ν (-r) := by
  rw [measureReal_def, randLaplaceMechanism_def,
    Measure.bind_apply hS (measurable_laplaceMeasure_inv (q d)).aemeasurable]
  have hae : (fun u ↦ TauCeti.Probability.laplaceMeasure (q d) u⁻¹ S) =ᵐ[ν]
      fun u ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-r * u)) := by
    filter_upwards [hpos] with u hu
    have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (q d) u⁻¹) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (inv_pos.mpr hu) (q d)
    rw [← ofReal_measureReal, hval hu]
  have hnonneg : 0 ≤ᵐ[ν] fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-r * u) :=
    ae_of_all _ fun _ ↦ mul_nonneg (by norm_num) (Real.exp_nonneg _)
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_half_exp_neg_mul hpos hr) hnonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg), integral_const_mul]
  rfl

/-- **Upper tail probability in terms of MGF** (Theorem 4.1): for a finite measure $\nu$
supported on $(0, \infty)$ and any $r \ge 0$,
$\mathcal{M}_q(d, \nu)((q(d) + r, \infty)) = \frac{1}{2} M_\nu(-r)$. -/
theorem randLaplaceMechanism_real_Ioi_eq {D : Type*} (q : D → ℝ) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hpos : ∀ᵐ u ∂ν, 0 < u) {r : ℝ} (hr : 0 ≤ r) (d : D) :
    (randLaplaceMechanism q ν d).real (Set.Ioi (q d + r)) = (1 / 2 : ℝ) * mgf id ν (-r) := by
  refine randLaplaceMechanism_real_tail_eq q hpos hr d measurableSet_Ioi fun {u} hu ↦ ?_
  rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure (inv_pos.mpr hu) (by linarith),
    show -((q d + r) - q d) / u⁻¹ = -r * u by rw [div_inv_eq_mul]; ring]
  ring

/-- **Lower tail probability in terms of MGF** (Theorem 4.1): for a finite measure $\nu$
supported on $(0, \infty)$ and any $r \ge 0$,
$\mathcal{M}_q(d, \nu)((-\infty, q(d) - r]) = \frac{1}{2} M_\nu(-r)$. -/
theorem randLaplaceMechanism_real_Iic_eq {D : Type*} (q : D → ℝ) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hpos : ∀ᵐ u ∂ν, 0 < u) {r : ℝ} (hr : 0 ≤ r) (d : D) :
    (randLaplaceMechanism q ν d).real (Set.Iic (q d - r)) = (1 / 2 : ℝ) * mgf id ν (-r) := by
  refine randLaplaceMechanism_real_tail_eq q hpos hr d measurableSet_Iic fun {u} hu ↦ ?_
  rw [TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le (inv_pos.mpr hu) (by linarith),
    show ((q d - r) - q d) / u⁻¹ = -r * u by rw [div_inv_eq_mul]; ring]
  ring

private lemma integrable_mul_exp_neg_mul {ν : Measure ℝ}
    (hnonneg : ∀ᵐ u ∂ν, 0 ≤ u) (hint : Integrable id ν) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun u : ℝ ↦ u * Real.exp (-u * r)) ν := by
  refine hint.mono' (by fun_prop) ?_
  filter_upwards [hnonneg] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg hu (Real.exp_nonneg _)), id_eq]
  have hexp_le : Real.exp (-u * r) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  nlinarith

/-- **Logarithmic convexity of the Randomized DP Laplace density** (Theorem 4.1): if $\nu$ is
supported on $[0, \infty)$ with $\int u\,\mathrm{d}\nu(u) < \infty$, then $p_\nu$ is
logarithmically convex on $[0, \infty)$. -/
theorem logConvexOn_randLaplaceDensity {ν : Measure ℝ}
    (hnonneg : ∀ᵐ u ∂ν, 0 ≤ u) (hint : Integrable id ν) :
    Convex.LogConvexOn (Set.Ici (0 : ℝ)) (randLaplaceDensity ν) := by
  refine Convex.logConvexOn_iff_forall_pos.mpr ⟨convex_Ici 0,
    fun w _ ↦ randLaplaceDensity_nonneg hnonneg w, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
  have hr : 0 ≤ a * r₁ + b * r₂ := by positivity [Set.mem_Ici.mp hr₁, Set.mem_Ici.mp hr₂]
  simp only [randLaplaceDensity_apply, smul_eq_mul, abs_of_nonneg (Set.mem_Ici.mp hr₁),
    abs_of_nonneg (Set.mem_Ici.mp hr₂), abs_of_nonneg hr]
  set f₁ : ℝ → ℝ := fun u ↦ u * Real.exp (-u * r₁)
  set f₂ : ℝ → ℝ := fun u ↦ u * Real.exp (-u * r₂)
  set f : ℝ → ℝ := fun u ↦ u * Real.exp (-u * (a * r₁ + b * r₂))
  have hf_eq : ∀ u : ℝ, 0 ≤ u → f u = f₁ u ^ a * f₂ u ^ b := fun u hu ↦ by
    dsimp only [f, f₁, f₂]
    rw [Real.mul_rpow hu (Real.exp_nonneg _), Real.mul_rpow hu (Real.exp_nonneg _),
      mul_mul_mul_comm, ← Real.rpow_add_of_nonneg hu (by linarith) (by linarith), hab,
      Real.rpow_one, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    exact congrArg (u * Real.exp ·) (by ring)
  have hint₁ := integrable_mul_exp_neg_mul hnonneg hint (Set.mem_Ici.mp hr₁)
  have hint₂ := integrable_mul_exp_neg_mul hnonneg hint (Set.mem_Ici.mp hr₂)
  have hint_f := integrable_mul_exp_neg_mul hnonneg hint hr
  have hf₁_nn : 0 ≤ᵐ[ν] f₁ := hnonneg.mono fun _ hu ↦ mul_nonneg hu (Real.exp_nonneg _)
  have hf₂_nn : 0 ≤ᵐ[ν] f₂ := hnonneg.mono fun _ hu ↦ mul_nonneg hu (Real.exp_nonneg _)
  set I₁ : ℝ := ∫ u, f₁ u ∂ν
  set I₂ : ℝ := ∫ u, f₂ u ∂ν
  set I : ℝ := ∫ u, f u ∂ν
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg_of_ae hf₁_nn
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg_of_ae hf₂_nn
  have hI_le : I ≤ I₁ ^ a * I₂ ^ b := by
    have hzero_branch : (I₁ = 0 ∨ I₂ = 0) → I ≤ I₁ ^ a * I₂ ^ b := by
      rintro (h0 | h0)
      · have hae0 := (integral_eq_zero_iff_of_nonneg_ae hf₁_nn hint₁).mp h0
        have hf0 : f =ᵐ[ν] 0 := by
          filter_upwards [hnonneg, hae0] with u hu h
          rw [hf_eq u hu, h, Pi.zero_apply, Real.zero_rpow ha.ne', zero_mul]
        rw [show I = 0 from integral_eq_zero_of_ae hf0]
        exact mul_nonneg (Real.rpow_nonneg hI₁_nn a) (Real.rpow_nonneg hI₂_nn b)
      · have hae0 := (integral_eq_zero_iff_of_nonneg_ae hf₂_nn hint₂).mp h0
        have hf0 : f =ᵐ[ν] 0 := by
          filter_upwards [hnonneg, hae0] with u hu h
          rw [hf_eq u hu, h, Pi.zero_apply, Real.zero_rpow hb.ne', mul_zero]
        rw [show I = 0 from integral_eq_zero_of_ae hf0]
        exact mul_nonneg (Real.rpow_nonneg hI₁_nn a) (Real.rpow_nonneg hI₂_nn b)
    rcases hI₁_nn.eq_or_lt with hI₁0 | hI₁_pos; · exact hzero_branch (Or.inl hI₁0.symm)
    rcases hI₂_nn.eq_or_lt with hI₂0 | hI₂_pos; · exact hzero_branch (Or.inr hI₂0.symm)
    rw [← div_le_one (mul_pos (Real.rpow_pos_of_pos hI₁_pos a) (Real.rpow_pos_of_pos hI₂_pos b))]
    have hpt : (fun u ↦ f u / (I₁ ^ a * I₂ ^ b)) ≤ᵐ[ν]
        fun u ↦ a * (f₁ u / I₁) + b * (f₂ u / I₂) := by
      filter_upwards [hnonneg] with u hu
      have hf₁u : 0 ≤ f₁ u := mul_nonneg hu (Real.exp_nonneg _)
      have hf₂u : 0 ≤ f₂ u := mul_nonneg hu (Real.exp_nonneg _)
      calc
        f u / (I₁ ^ a * I₂ ^ b) = (f₁ u / I₁) ^ a * (f₂ u / I₂) ^ b := by
          rw [hf_eq u hu, ← div_mul_div_comm,
            ← Real.div_rpow hf₁u hI₁_nn a, ← Real.div_rpow hf₂u hI₂_nn b]
        _ ≤ a * (f₁ u / I₁) + b * (f₂ u / I₂) :=
          Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
            (div_nonneg hf₁u hI₁_nn) (div_nonneg hf₂u hI₂_nn) hab
    have hint_rhs := ((hint₁.div_const I₁).const_mul a).add ((hint₂.div_const I₂).const_mul b)
    calc
      I / (I₁ ^ a * I₂ ^ b) = ∫ u, f u / (I₁ ^ a * I₂ ^ b) ∂ν := (integral_div _ _).symm
      _ ≤ ∫ u, (a * (f₁ u / I₁) + b * (f₂ u / I₂)) ∂ν :=
          integral_mono_ae (hint_f.div_const _) hint_rhs hpt
      _ = a * (I₁ / I₁) + b * (I₂ / I₂) := by
          rw [integral_add ((hint₁.div_const I₁).const_mul a) ((hint₂.div_const I₂).const_mul b),
            integral_const_mul, integral_const_mul, integral_div, integral_div]
      _ = 1 := by rw [div_self hI₁_pos.ne', div_self hI₂_pos.ne', mul_one, mul_one, hab]
  have hhalf : (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b := by
    rw [← Real.rpow_add_of_nonneg (by norm_num) ha.le hb.le, hab, Real.rpow_one]
  calc
    (1 / 2 : ℝ) * I ≤ (1 / 2 : ℝ) * (I₁ ^ a * I₂ ^ b) := by linarith
    _ = ((1 / 2 : ℝ) * I₁) ^ a * ((1 / 2 : ℝ) * I₂) ^ b := by
        rw [Real.mul_rpow (by norm_num) hI₁_nn, Real.mul_rpow (by norm_num) hI₂_nn,
          ← mul_mul_mul_comm, ← hhalf]

/-- Symmetric half-line counterpart of `logConvexOn_randLaplaceDensity`: if $\nu$ is supported on
$[0, \infty)$ with $\int u\,\mathrm{d}\nu(u) < \infty$, then $p_\nu$ is logarithmically convex on
$(-\infty, 0]$. -/
theorem logConvexOn_randLaplaceDensity_Iic {ν : Measure ℝ}
    (hnonneg : ∀ᵐ u ∂ν, 0 ≤ u) (hint : Integrable id ν) :
    Convex.LogConvexOn (Set.Iic (0 : ℝ)) (randLaplaceDensity ν) := by
  have hneg := (logConvexOn_randLaplaceDensity hnonneg hint).comp_linearMap
    (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  rw [show ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Set.Ici (0 : ℝ)) = Set.Iic (0 : ℝ) by ext x; simp]
    at hneg
  exact hneg.congr fun x _ ↦ by simp

/-- Symmetric Laplace mixture densities peak at $0$ and are therefore not log-convex across $0$ on
all of $\mathbb{R}$, as witnessed by $\nu = \delta_1$ ($p_{\delta_1}(0) = 1/2 > \frac{1}{2}e^{-1}
= p_{\delta_1}(-1)^{1/2} p_{\delta_1}(1)^{1/2}$). -/
theorem not_logConvexOn_univ_randLaplaceDensity_dirac :
    ¬ Convex.LogConvexOn Set.univ (randLaplaceDensity (Measure.dirac (1 : ℝ))) := by
  intro h
  have hle := h.apply_le (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
  rw [h0] at hle
  have hd : ∀ w : ℝ, randLaplaceDensity (Measure.dirac (1 : ℝ)) w =
      (1 / 2 : ℝ) * Real.exp (-|w|) := fun w ↦ by
    simp [integral_dirac]
  rw [hd 0, hd (-1), hd 1, abs_zero, neg_zero, Real.exp_zero, mul_one, abs_neg, abs_one] at hle
  have hsq : ((1 / 2 : ℝ) * Real.exp (-1)) ^ (1 / 2 : ℝ) *
      ((1 / 2 : ℝ) * Real.exp (-1)) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.exp (-1) := by
    rw [← Real.rpow_add (by positivity)]
    norm_num
  rw [hsq] at hle
  have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- **Injectivity of the Randomized DP Laplace mechanism** (Theorem 4.1): two finite mixing
distributions $\nu_1, \nu_2$ supported on $(0, \infty)$ that induce the same output law
$\mathcal{M}_q(d, \nu_1) = \mathcal{M}_q(d, \nu_2)$ at a single database $d$ must be equal. -/
theorem randLaplaceMechanism_injective {D : Type*} (q : D → ℝ) (d : D)
    {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hpos₁ : ∀ᵐ u ∂ν₁, 0 < u) (hpos₂ : ∀ᵐ u ∂ν₂, 0 < u)
    (heq : randLaplaceMechanism q ν₁ d = randLaplaceMechanism q ν₂ d) :
    ν₁ = ν₂ := by
  have hmgf : ∀ n : ℕ, mgf id ν₁ (-(n : ℝ)) = mgf id ν₂ (-(n : ℝ)) := fun n ↦ by
    have h1 := randLaplaceMechanism_real_Ioi_eq q hpos₁ (Nat.cast_nonneg n) d
    have h2 := randLaplaceMechanism_real_Ioi_eq q hpos₂ (Nat.cast_nonneg n) d
    rw [heq] at h1; linarith
  have hlap_eq : ∀ {ν : Measure ℝ} (hpos : ∀ᵐ u ∂ν, 0 < u) (n : ℕ),
      TauCeti.laplaceTransform (ν.map Real.toNNReal) n = mgf id ν (-(n : ℝ)) := fun {ν} hpos n ↦ by
    rw [TauCeti.laplaceTransform_apply,
      integral_map measurable_real_toNNReal.aemeasurable (by fun_prop), mgf]
    refine integral_congr_ae (hpos.mono fun u hu ↦ ?_)
    dsimp only [id_eq]
    rw [Real.coe_toNNReal u hu.le]
    exact congrArg Real.exp (by ring)
  have hmap_nn : ν₁.map Real.toNNReal = ν₂.map Real.toNNReal :=
    TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ by
      rw [hlap_eq hpos₁ n, hlap_eq hpos₂ n, hmgf n]
  have hrecover : ∀ {ν : Measure ℝ} (hpos : ∀ᵐ u ∂ν, 0 < u),
      (ν.map Real.toNNReal).map (NNReal.toReal : ℝ≥0 → ℝ) = ν := fun {ν} hpos ↦ by
    rw [Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
    have hae : (NNReal.toReal ∘ Real.toNNReal : ℝ → ℝ) =ᵐ[ν] id :=
      hpos.mono fun u hu ↦ Real.coe_toNNReal u hu.le
    rw [Measure.map_congr hae, Measure.map_id]
  rw [← hrecover hpos₁, hmap_nn, hrecover hpos₂]

/-- **MGF of a linear combination of independent random variables** (Theorem 4.2): if
$X_1, \dots, X_n$ are mutually independent real random variables, then
$M_{\sum_{i=1}^n a_i X_i}(t) = \prod_{i=1}^n M_{X_i}(a_i t)$. -/
theorem mgf_linearCombination {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (a : Fin n → ℝ)
    (h_indep : iIndepFun X P) (h_meas : ∀ i, Measurable (X i)) (t : ℝ) :
    mgf (fun ω ↦ ∑ i : Fin n, a i * X i ω) P t = ∏ i : Fin n, mgf (X i) P (a i * t) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ a i * X i ω
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun i x ↦ a i * x) (fun i ↦ measurable_const_mul (a i))
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (measurable_const_mul (a i)).comp (h_meas i)
  have hsum_eq : (fun ω ↦ ∑ i : Fin n, a i * X i ω) = ∑ i ∈ Finset.univ, Y i := by ext ω; simp [Y]
  rw [hsum_eq, hY_indep.mgf_sum hY_meas]
  exact Finset.prod_congr rfl fun i _ ↦ ProbabilityTheory.mgf_const_mul (a i)

/-- Pure differential privacy budget
$\varepsilon(\nu, \Delta q) = \ln\bigl(\mathbb{E}[1/b] / M'_{1/b}(-\Delta q)\bigr)$
achieved by the Randomized DP Laplace mechanism (Theorem 4.3). -/
@[expose] noncomputable def randLaplacePrivacyParam (ν : Measure ℝ) (Δq : ℝ) : ℝ :=
  Real.log ((∫ u, u ∂ν) / deriv (mgf id ν) (-Δq))
lemma randLaplacePrivacyParam_def (ν : Measure ℝ) (Δq : ℝ) :
    randLaplacePrivacyParam ν Δq = Real.log ((∫ u, u ∂ν) / deriv (mgf id ν) (-Δq)) := rfl
@[simp, grind =]
lemma randLaplacePrivacyParam_apply (ν : Measure ℝ) (Δq : ℝ) :
    randLaplacePrivacyParam ν Δq = Real.log ((∫ u, u ∂ν) / deriv (mgf id ν) (-Δq)) := rfl

private lemma integrableExpSet_Iic_zero_subset {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hnonneg : ∀ᵐ u ∂ν, 0 ≤ u) :
    Set.Iic (0 : ℝ) ⊆ integrableExpSet id ν := fun t ht ↦ by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hnonneg] with u hu
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg ht hu

private theorem randLaplaceMechanism_isPureDP_core {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hpos : ∀ᵐ u ∂ν, 0 < u)
    {Δq : ℝ} (hΔq : 0 ≤ Δq)
    (hint_id : Integrable id ν)
    (hΔq_int : -Δq ∈ interior (integrableExpSet id ν))
    (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δq) :
    IsMechanismPureDP Adj (randLaplaceMechanism q ν) (randLaplacePrivacyParam ν Δq) := by
  have hnonneg : ∀ᵐ u ∂ν, 0 ≤ u := hpos.mono fun _ hu ↦ hu.le
  set ψ : ℝ → ℝ := fun t ↦ ∫ u, u * Real.exp (t * u) ∂ν
  have hint_ψ : ∀ t : ℝ, t ≤ 0 → Integrable (fun u : ℝ ↦ u * Real.exp (t * u)) ν := fun t ht ↦
    (integrable_mul_exp_neg_mul hnonneg hint_id (neg_nonneg.mpr ht)).congr
      (ae_of_all _ fun u ↦ congrArg (u * Real.exp ·) (by ring))
  have hψ_pos : ∀ t : ℝ, t ≤ 0 → 0 < ψ t := fun t ht ↦ by
    rw [integral_pos_iff_support_of_nonneg_ae
      (hnonneg.mono fun u hu ↦ mul_nonneg hu (Real.exp_nonneg _)) (hint_ψ t ht)]
    have hsupp : Function.support (fun u : ℝ ↦ u * Real.exp (t * u)) =ᵐ[ν] Set.univ := by
      filter_upwards [hpos] with u hu; simp [Function.mem_support, hu.ne']
    rw [measure_congr hsupp, measure_univ]; exact zero_lt_one
  have hψ_mono : ∀ {s t : ℝ}, s ≤ t → t ≤ 0 → ψ s ≤ ψ t := fun {s t} hst ht ↦
    integral_mono_ae (hint_ψ s (hst.trans ht)) (hint_ψ t ht)
      (hnonneg.mono fun _ hu ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst hu)) hu)
  have hψ_logconv : Convex.LogConvexOn (Set.Iic (0 : ℝ)) ψ := by
    have hneg := (logConvexOn_randLaplaceDensity hnonneg hint_id).comp_linearMap
      (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    rw [show ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Set.Ici (0 : ℝ)) = Set.Iic (0 : ℝ) by ext t; simp]
      at hneg
    refine (hneg.const_mul (by norm_num : (0 : ℝ) ≤ 2)).congr fun t ht ↦ ?_
    dsimp only [ψ]; simp only [Function.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
    rw [randLaplaceDensity_def, abs_neg, abs_of_nonpos (Set.mem_Iic.mp ht)]
    simp_rw [show ∀ u : ℝ, -u * -t = t * u from fun u ↦ by ring]; ring
  have hψ0 : ψ 0 = ∫ u, u ∂ν := by simp [ψ]
  have hψΔq : ψ (-Δq) = deriv (mgf id ν) (-Δq) := by rw [ProbabilityTheory.deriv_mgf hΔq_int]; rfl
  have hexp_ε : Real.exp (randLaplacePrivacyParam ν Δq) = ψ 0 / ψ (-Δq) := by
    rw [randLaplacePrivacyParam_def, ← hψ0, ← hψΔq,
      Real.exp_log (div_pos (hψ_pos 0 le_rfl) (hψ_pos (-Δq) (neg_nonpos.mpr hΔq)))]
  have hdens_ratio : ∀ w w' : ℝ, |w - w'| ≤ Δq →
      randLaplaceDensity ν w ≤
        Real.exp (randLaplacePrivacyParam ν Δq) * randLaplaceDensity ν w' := by
    intro w w' hww'
    have hψ_dens : ∀ z : ℝ, randLaplaceDensity ν z = (1 / 2 : ℝ) * ψ (-|z|) := fun z ↦ by
      rw [randLaplaceDensity_def]; congr 2 with u; exact congrArg (u * Real.exp ·) (by ring)
    rw [hψ_dens w, hψ_dens w', hexp_ε]
    have htri : -|w| - Δq ≤ -|w'| := by
      have h1 : |w'| ≤ |w' - w| + |w| := by simpa using abs_add_le (w' - w) w
      rw [abs_sub_comm] at h1; linarith
    have hmono : ψ (-|w| - Δq) ≤ ψ (-|w'|) := hψ_mono htri (neg_nonpos.mpr (abs_nonneg w'))
    have hprod_le : ψ (-|w|) * ψ (-Δq) ≤ ψ 0 * ψ (-|w| - Δq) := by
      set S : ℝ := |w| + Δq
      have hS_nn : 0 ≤ S := add_nonneg (abs_nonneg w) hΔq
      rcases hS_nn.eq_or_lt with hS0 | hS_pos
      · have hw0 : |w| = 0 := by linarith [abs_nonneg w]
        have hΔ0 : Δq = 0 := by linarith
        simp [hw0, hΔ0]
      · set a : ℝ := |w| / S
        set b : ℝ := Δq / S
        have ha : 0 ≤ a := div_nonneg (abs_nonneg w) hS_nn
        have hb : 0 ≤ b := div_nonneg hΔq hS_nn
        have hab : a + b = 1 := by rw [← add_div]; exact div_self hS_pos.ne'
        have hcomb1 : a • (-S) + b • (0 : ℝ) = -|w| := by
          simp only [smul_eq_mul, mul_zero, add_zero, a]; rw [mul_neg, div_mul_cancel₀ _ hS_pos.ne']
        have hcomb2 : b • (-S) + a • (0 : ℝ) = -Δq := by
          simp only [smul_eq_mul, mul_zero, add_zero, b]; rw [mul_neg, div_mul_cancel₀ _ hS_pos.ne']
        have hlc1 := hψ_logconv.apply_le (Set.mem_Iic.mpr (neg_nonpos.mpr hS_nn))
          (Set.mem_Iic.mpr le_rfl) ha hb hab
        have hlc2 := hψ_logconv.apply_le (Set.mem_Iic.mpr (neg_nonpos.mpr hS_nn))
          (Set.mem_Iic.mpr le_rfl) hb ha (add_comm a b ▸ hab)
        rw [hcomb1] at hlc1; rw [hcomb2] at hlc2
        calc
          ψ (-|w|) * ψ (-Δq)
              ≤ (ψ (-S) ^ a * ψ 0 ^ b) * (ψ (-S) ^ b * ψ 0 ^ a) :=
            mul_le_mul hlc1 hlc2 (hψ_pos (-Δq) (neg_nonpos.mpr hΔq)).le
              (mul_nonneg (Real.rpow_nonneg (hψ_pos (-S) (neg_nonpos.mpr hS_nn)).le a)
                (Real.rpow_nonneg (hψ_pos 0 le_rfl).le b))
          _ = ψ (-S) ^ (a + b) * ψ 0 ^ (b + a) := by
              rw [mul_mul_mul_comm, ← Real.rpow_add (hψ_pos (-S) (neg_nonpos.mpr hS_nn)),
                ← Real.rpow_add (hψ_pos 0 le_rfl)]
          _ = ψ 0 * ψ (-|w| - Δq) := by
              rw [hab, add_comm b a, hab, Real.rpow_one, Real.rpow_one,
                show -S = -|w| - Δq by simp [S]; ring, mul_comm]
    have hdiv_le : ψ (-|w|) ≤ (ψ 0 / ψ (-Δq)) * ψ (-|w'|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (hψ_pos (-Δq) (neg_nonpos.mpr hΔq))]
      exact hprod_le.trans (mul_le_mul_of_nonneg_left hmono (hψ_pos 0 le_rfl).le)
    nlinarith
  have hstep : ∀ d₁ d₂ : D, |q d₁ - q d₂| ≤ Δq → ∀ E : Set ℝ, MeasurableSet E →
      (randLaplaceMechanism q ν d₁).real E ≤
        Real.exp (randLaplacePrivacyParam ν Δq) * (randLaplaceMechanism q ν d₂).real E := by
    intro d₁ d₂ hq₁₂ E hE
    have hprob₂ := isProbabilityMeasure_randLaplaceMechanism q hpos d₂
    have hmeas_le : randLaplaceMechanism q ν d₁ E ≤
        ENNReal.ofReal (Real.exp (randLaplacePrivacyParam ν Δq)) *
          randLaplaceMechanism q ν d₂ E := by
      rw [randLaplaceMechanism_eq_withDensity q hpos hint_id d₁,
        randLaplaceMechanism_eq_withDensity q hpos hint_id d₂,
        withDensity_apply _ hE, withDensity_apply _ hE,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hdens_ratio (x - q d₁) (x - q d₂)
        (by rw [show (x - q d₁) - (x - q d₂) = -(q d₁ - q d₂) by ring, abs_neg]; exact hq₁₂))
    have hfin : ENNReal.ofReal (Real.exp (randLaplacePrivacyParam ν Δq)) *
        randLaplaceMechanism q ν d₂ E ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top (by rw [hprob₂.measure_univ]; exact ENNReal.one_ne_top)
          (measure_mono (Set.subset_univ E)))
    have hreal := ENNReal.toReal_mono hfin hmeas_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
    rw [measureReal_def, measureReal_def]; exact hreal
  rw [isMechanismPureDP_iff, isMechanismApproxDP_iff]
  intro d d' hadj
  have _ := isProbabilityMeasure_randLaplaceMechanism q hpos d
  have _ := isProbabilityMeasure_randLaplaceMechanism q hpos d'
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  rw [approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨hstep d d' (hq hadj) E hE, hstep d' d (by simpa [abs_sub_comm] using hq hadj) E hE⟩

/-- **Pure differential privacy of the Randomized DP Laplace mechanism** (Theorem 4.3): if $\nu$ is
a probability distribution supported on $(0, \infty)$ whose MGF contains $0$ in the interior of its
domain, and $q : D \to \mathbb{R}$ has sensitivity at most $\Delta q \ge 0$, then
$\mathcal{M}_q(\cdot, \nu)$ is $\varepsilon(\nu, \Delta q)$-differentially private. -/
theorem randLaplaceMechanism_isPureDP {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hpos : ∀ᵐ u ∂ν, 0 < u)
    {Δq : ℝ} (hΔq : 0 ≤ Δq)
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id ν))
    (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δq) :
    IsMechanismPureDP Adj (randLaplaceMechanism q ν) (randLaplacePrivacyParam ν Δq) := by
  refine randLaplaceMechanism_isPureDP_core hpos hΔq
    (integrable_of_mem_interior_integrableExpSet h0) ?_ hq
  rcases hΔq.eq_or_lt with rfl | hΔq_pos
  · simpa using h0
  · exact interior_mono (integrableExpSet_Iic_zero_subset (hpos.mono fun _ hu ↦ hu.le))
      (by rw [interior_Iic]; exact neg_lt_zero.mpr hΔq_pos)

/-- Positive-sensitivity variant of Theorem 4.3: for $\Delta q > 0$, pure differential privacy at
budget `randLaplacePrivacyParam ν Δq` holds whenever $\nu$ has finite mean $\int u\,\mathrm{d}\nu$,
without requiring $0 \in \mathrm{int}(\mathrm{integrableExpSet}(\mathrm{id}, \nu))$. -/
theorem randLaplaceMechanism_isPureDP_of_pos {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hpos : ∀ᵐ u ∂ν, 0 < u)
    (hint : Integrable id ν) {Δq : ℝ} (hΔq : 0 < Δq)
    (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δq) :
    IsMechanismPureDP Adj (randLaplaceMechanism q ν) (randLaplacePrivacyParam ν Δq) :=
  randLaplaceMechanism_isPureDP_core hpos hΔq.le hint
    (interior_mono (integrableExpSet_Iic_zero_subset (hpos.mono fun _ hu ↦ hu.le))
      (by rw [interior_Iic]; exact neg_lt_zero.mpr hΔq))
    hq

/-- Closed-form pure differential privacy budget for a Randomized DP Laplace mechanism whose
inverse scale is a linear combination $1/b = \sum_{i=1}^n a_i X_i$ (Corollary 4.4). -/
@[expose] noncomputable def combinedRandLaplacePrivacyParam {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) (a : Fin n → ℝ) (Δq : ℝ) : ℝ :=
  Real.log ((∑ j : Fin n, a j * ∫ ω, X j ω ∂P) /
    (∑ j : Fin n, a j * deriv (mgf (X j) P) (-a j * Δq) *
      ∏ i ∈ Finset.univ.erase j, mgf (X i) P (-a i * Δq)))

lemma combinedRandLaplacePrivacyParam_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) (a : Fin n → ℝ) (Δq : ℝ) :
    combinedRandLaplacePrivacyParam P X a Δq =
      Real.log ((∑ j : Fin n, a j * ∫ ω, X j ω ∂P) /
        (∑ j : Fin n, a j * deriv (mgf (X j) P) (-a j * Δq) *
          ∏ i ∈ Finset.univ.erase j, mgf (X i) P (-a i * Δq))) := rfl

@[simp, grind =]
lemma combinedRandLaplacePrivacyParam_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) (a : Fin n → ℝ) (Δq : ℝ) :
    combinedRandLaplacePrivacyParam P X a Δq =
      Real.log ((∑ j : Fin n, a j * ∫ ω, X j ω ∂P) /
        (∑ j : Fin n, a j * deriv (mgf (X j) P) (-a j * Δq) *
          ∏ i ∈ Finset.univ.erase j, mgf (X i) P (-a i * Δq))) := rfl

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t) (∑ j ∈ s, f' j * ∏ i ∈ s.erase j, f i x) x := by
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using hasDerivAt_const x (1 : ℝ)
  | @insert j s hj ih =>
    simp_rw [Finset.prod_insert hj]
    refine ((hf j (Finset.mem_insert_self j s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_deriv ?_
    rw [Finset.sum_insert hj, Finset.erase_insert hj]
    have herase : ∀ i ∈ s, (insert j s).erase i = insert j (s.erase i) := fun i hi ↦ by
      ext k; simp only [Finset.mem_erase, Finset.mem_insert]; grind
    have hsum : ∑ i ∈ s, f' i * ∏ k ∈ (insert j s).erase i, f k x =
        f j x * ∑ i ∈ s, f' i * ∏ k ∈ s.erase i, f k x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [herase i hi, Finset.prod_insert (by simp [hj])]; ring
    rw [hsum]

/-- **Pure differential privacy for linear combinations of independent inverse scales**
(Corollary 4.4): when $1/b = \sum_{i=1}^n a_i X_i$ is positive almost surely for mutually
independent $X_1, \dots, X_n$ whose MGFs contain $0$ and $-a_i \Delta q$ in the interiors of their
domains, the resulting Randomized DP Laplace mechanism is
`combinedRandLaplacePrivacyParam P X a Δq`-differentially private. -/
theorem randLaplaceMechanism_linearCombination_isPureDP {D Ω : Type*} [MeasurableSpace Ω]
    {Adj : D → D → Prop} {q : D → ℝ} {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (a : Fin n → ℝ)
    (h_indep : iIndepFun X P) (h_meas : ∀ i, Measurable (X i))
    (hpos : ∀ᵐ ω ∂P, 0 < ∑ i : Fin n, a i * X i ω)
    {Δq : ℝ} (hΔq : 0 ≤ Δq)
    (h0 : ∀ i : Fin n, (0 : ℝ) ∈ interior (integrableExpSet (X i) P))
    (hΔq_int : ∀ i : Fin n, -a i * Δq ∈ interior (integrableExpSet (X i) P))
    (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δq) :
    IsMechanismPureDP Adj
      (randLaplaceMechanism q (P.map fun ω ↦ ∑ i : Fin n, a i * X i ω))
      (combinedRandLaplacePrivacyParam P X a Δq) := by
  have _ : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin n, a i * X i ω
  have hY_meas : Measurable Y :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (h_meas i).const_mul (a i)
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
  have hpos_map : ∀ᵐ u ∂(P.map Y), 0 < u :=
    (ae_map_iff hY_meas.aemeasurable measurableSet_Ioi).mpr hpos
  have hint_mem : ∀ t₀ : ℝ,
      (∀ i : Fin n, a i * t₀ ∈ interior (integrableExpSet (X i) P)) →
      t₀ ∈ interior (integrableExpSet id (P.map Y)) := fun t₀ ht₀ ↦ by
    let U : Set ℝ := ⋂ i : Fin n, (fun t ↦ a i * t) ⁻¹' interior (integrableExpSet (X i) P)
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun i ↦ isOpen_interior.preimage (continuous_const.mul continuous_id)
    have hU_sub : U ⊆ integrableExpSet id (P.map Y) := fun t ht ↦ by
      change Integrable (fun u ↦ Real.exp (t * id u)) (P.map Y)
      rw [integrable_map_measure (by fun_prop) hY_meas.aemeasurable]
      let Z : Fin n → Ω → ℝ := fun i ω ↦ (a i * t) * X i ω
      have hZ_indep : iIndepFun Z P :=
        h_indep.comp (fun i x ↦ (a i * t) * x) (fun i ↦ measurable_const_mul (a i * t))
      have hZ_meas : ∀ i, Measurable (Z i) :=
        fun i ↦ (measurable_const_mul (a i * t)).comp (h_meas i)
      have hZ_int : ∀ i ∈ Finset.univ, Integrable (fun ω ↦ Real.exp (1 * Z i ω)) P := fun i _ ↦
        (integrable_of_mem_integrableExpSet (interior_subset (Set.mem_iInter.mp ht i))).congr
          (ae_of_all _ fun ω ↦ by simp [Z])
      refine (hZ_indep.integrable_exp_mul_sum hZ_meas hZ_int).congr (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Function.comp_apply, id_eq, Y, Z]
      rw [one_mul, Finset.mul_sum, Finset.sum_apply]
      exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by ring)
    exact mem_interior.mpr ⟨U, hU_sub, hU_open, Set.mem_iInter.mpr ht₀⟩
  have hparam_eq : randLaplacePrivacyParam (P.map Y) Δq =
      combinedRandLaplacePrivacyParam P X a Δq := by
    rw [randLaplacePrivacyParam_def, combinedRandLaplacePrivacyParam_def]
    congr 2
    · change ∫ u, id u ∂(P.map Y) = _
      rw [integral_map hY_meas.aemeasurable aestronglyMeasurable_id]
      have hint_X : ∀ i ∈ Finset.univ, Integrable (fun ω ↦ a i * X i ω) P :=
        fun i _ ↦ (integrable_of_mem_interior_integrableExpSet (h0 i)).const_mul (a i)
      change ∫ ω, ∑ j : Fin n, a j * X j ω ∂P = ∑ j : Fin n, a j * ∫ ω, X j ω ∂P
      rw [integral_finsetSum Finset.univ hint_X]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (a j) (X j)
    · have hmgf_eq : mgf id (P.map Y) = fun t ↦ ∏ i : Fin n, mgf (X i) P (a i * t) := by
        ext t; rw [ProbabilityTheory.mgf_id_map hY_meas.aemeasurable]
        exact mgf_linearCombination a h_indep h_meas t
      rw [hmgf_eq]
      have hderiv : HasDerivAt (fun t ↦ ∏ i : Fin n, mgf (X i) P (a i * t))
          (∑ j : Fin n, (deriv (mgf (X j) P) (a j * (-Δq)) * a j) *
            ∏ i ∈ Finset.univ.erase j, mgf (X i) P (a i * (-Δq))) (-Δq) := by
        refine hasDerivAt_finset_prod Finset.univ fun i _ ↦ ?_
        have hlin : HasDerivAt (fun t : ℝ ↦ a i * t) (a i) (-Δq) := by
          simpa using (hasDerivAt_id (-Δq)).const_mul (a i)
        have hdiff : DifferentiableAt ℝ (mgf (X i) P) (a i * (-Δq)) :=
          ProbabilityTheory.differentiableAt_mgf (by simpa [neg_mul, mul_neg] using hΔq_int i)
        exact hdiff.hasDerivAt.comp (-Δq) hlin
      rw [hderiv.deriv]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show a j * (-Δq) = -a j * Δq by ring,
        show ∏ i ∈ Finset.univ.erase j, mgf (X i) P (a i * (-Δq)) =
          ∏ i ∈ Finset.univ.erase j, mgf (X i) P (-a i * Δq) from
          Finset.prod_congr rfl fun i _ ↦ congrArg (mgf (X i) P) (by ring)]
      ring
  rw [← hparam_eq]
  exact randLaplaceMechanism_isPureDP hpos_map hΔq (hint_mem 0 fun i ↦ by simpa using h0 i) hq

/-- Specialization check: for $\nu = \delta_{u_0}$ ($u_0 > 0$), `randLaplacePrivacyParam`
reduces to the classical Laplace privacy budget $u_0 \Delta q = \Delta q / b$. -/
lemma randLaplacePrivacyParam_dirac {u₀ : ℝ} (hu₀ : 0 < u₀) (Δq : ℝ) :
    randLaplacePrivacyParam (Measure.dirac u₀) Δq = u₀ * Δq := by
  have hmgf : mgf id (Measure.dirac u₀) = fun t ↦ Real.exp (u₀ * t) := by
    ext t; rw [mgf, integral_dirac, id_eq, mul_comm]
  have hderiv : deriv (mgf id (Measure.dirac u₀)) (-Δq) = u₀ * Real.exp (-u₀ * Δq) := by
    rw [hmgf]
    have h1 : HasDerivAt (fun t : ℝ ↦ u₀ * t) u₀ (-Δq) := by
      simpa using (hasDerivAt_id (-Δq)).const_mul u₀
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (u₀ * t)) (Real.exp (u₀ * (-Δq)) * u₀) (-Δq) :=
      (Real.hasDerivAt_exp (u₀ * (-Δq))).comp (-Δq) h1
    rw [hd.deriv, mul_comm, show u₀ * (-Δq) = -u₀ * Δq by ring]
  rw [randLaplacePrivacyParam_def, integral_dirac, hderiv,
    div_mul_eq_div_div, div_self hu₀.ne', one_div, ← Real.exp_neg, Real.log_exp]; ring

/-- Non-vacuity witness: on `Fin 2 → Bool`, `randLaplaceMechanism_isPureDP` yields pure
$1$-differential privacy for the first-coordinate indicator query under $\nu = \delta_1$. -/
lemma exists_randLaplaceMechanism_isPureDP_bool :
    ∃ (q : (Fin 2 → Bool) → ℝ) (ν : Measure ℝ),
      IsProbabilityMeasure ν ∧ (∀ᵐ u ∂ν, 0 < u) ∧
      IsMechanismPureDP AdjacentDatasets (randLaplaceMechanism q ν) 1 := by
  let q : (Fin 2 → Bool) → ℝ := fun d ↦ if d 0 then 1 else 0
  let ν : Measure ℝ := Measure.dirac 1
  have hpos : ∀ᵐ u ∂ν, 0 < u := by rw [ae_dirac_iff measurableSet_Ioi]; norm_num
  have hint_univ : integrableExpSet id ν = Set.univ := by
    ext t; simp [integrableExpSet, ν, integrable_dirac]
  refine ⟨q, ν, inferInstance, hpos, ?_⟩
  have hdp := randLaplaceMechanism_isPureDP (Adj := AdjacentDatasets) (q := q) hpos
    zero_le_one (by rw [hint_univ]; simp)
    fun d d' _ ↦ by dsimp [q]; cases d 0 <;> cases d' 0 <;> norm_num
  have hdirac := randLaplacePrivacyParam_dirac zero_lt_one 1
  rw [one_mul] at hdirac; rwa [← hdirac]

end Papers.arxiv_2209_01468
