module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11850.SphericalHeatKernel

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Small-Time Normalization Asymptotic for the Spherical Heat Kernel

Building on the single-site spherical heat kernel approximation $U(t)$ (`SphericalHeatKernel.lean`),
we formalize the small-time normalization asymptotic of Ira Herbst, *Griffiths inequalities for
non-interacting rotors* (`arXiv:2209.11850v1`, Section 2, lines 433–434):

Using the hemisphere chart on $\mathbb{S}^d$ ($d \ge 1$) and Gaussian moments on $\mathbb{R}^d$,
we prove $c(t) (4\pi t)^{d/2} \to A_d$ and $A_d^{-1} c(t) (4\pi t)^{d/2} \to 1$ as $t \to 0^+$.

## Main declarations

- `tendsto_sphereArea_mul_integral_norm_pow_heatKernelUnnorm`: asymptotic
  $A_d (4\pi t)^{-d/2} t^{-m/2} \int_{\mathbb{S}^d} \|\tau - e_0\|^m e^{-\|\tau - e_0\|^2/(4t)}
  \, d\sigma(\tau) \to \mu_{d,m}$ as $t \to 0^+$ for $m \in \{0, 2\}$.
- `tendsto_inv_sphereArea_mul_heatKernelNormConst_mul`, `tendsto_heatKernelNormConst_mul`:
  small-time asymptotic $c(t)(4\pi t)^{d/2} \to A_d$ (Section 2, lines 433–434).

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 2, lines 433–434):
  - Small-time normalization asymptotic $c(t) = A_{n-1}(4\pi t)^{-(n-1)/2}(1 + O(t))$
    (lines 433–434): `tendsto_heatKernelNormConst_mul`,
    `tendsto_inv_sphereArea_mul_heatKernelNormConst_mul`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2209_11850

/-! ### 1. Gaussian Moments and Small-Time Normalization Asymptotic ($d \ge 1$) -/

private lemma tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (s : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t ^ s * Real.exp (-c / t)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-s) c hc).comp tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv, neg_mul,
    div_eq_mul_inv, mul_comm c t⁻¹]

lemma integrable_euclidean_norm_pow_mul_exp_neg_mul_norm_sq (d m : ℕ) {α : ℝ}
    (hα : 0 < α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ m * Real.exp (-α * ‖x‖ ^ 2)) volume := by
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · have : CompactSpace (EuclideanSpace ℝ (Fin d)) := Finite.compactSpace
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  · refine (integrable_fun_norm_addHaar volume
      (f := fun r : ℝ ↦ r ^ m * Real.exp (-α * r ^ 2))).mpr ?_
    set k : ℕ := Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 + m
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := (k : ℝ)) (b := α)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) two_pos hα).congr_fun (fun r _ ↦ ?_)
      measurableSet_Ioi
    simp only [smul_eq_mul, Real.rpow_natCast, Real.rpow_two, k, pow_add]
    ring

private lemma integrable_euclidean_exp_neg_mul_norm_sq (d : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-α * ‖x‖ ^ 2)) volume := by
  simpa using integrable_euclidean_norm_pow_mul_exp_neg_mul_norm_sq d 0 hα

private lemma integral_euclidean_exp_neg_mul_norm_sq (d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-α * ‖x‖ ^ 2) =
      (Real.pi / α) ^ ((d : ℝ) / 2) := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      volume volume := PiLp.volume_preserving_toLp (Fin d)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-α * ‖x‖ ^ 2)).aestronglyMeasurable]
  have hprod : (fun v : Fin d → ℝ ↦ Real.exp (-α * ‖WithLp.toLp 2 v‖ ^ 2)) =
      fun v : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-α * (v i) ^ 2) := by
    ext v
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  change ∫ v : Fin d → ℝ, ∏ i : Fin d, Real.exp (-α * (v i) ^ 2)
      ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
    (f := fun (_ : Fin d) (u : ℝ) ↦ Real.exp (-α * u ^ 2))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [integral_gaussian α, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (div_pos Real.pi_pos hα).le]
  congr 1; ring

private lemma integral_sq_mul_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) :
    ∫ u : ℝ, u ^ 2 * Real.exp (-α * u ^ 2) = (2 * α)⁻¹ * Real.sqrt (Real.pi / α) := by
  have hint : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-α * u ^ 2)) volume := by
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hα (by norm_num : (-1 : ℝ) < 2)
  have hlim : Tendsto (fun R : ℕ ↦ ∫ u in (-(R : ℝ))..(R : ℝ), u ^ 2 * Real.exp (-α * u ^ 2))
      atTop (𝓝 (∫ u : ℝ, u ^ 2 * Real.exp (-α * u ^ 2))) :=
    intervalIntegral_tendsto_integral hint
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hlim0 : Tendsto (fun R : ℕ ↦ (2 * α)⁻¹ * ∫ u in (-(R : ℝ))..(R : ℝ), Real.exp (-α * u ^ 2))
      atTop (𝓝 ((2 * α)⁻¹ * Real.sqrt (Real.pi / α))) := by
    rw [← integral_gaussian α]
    exact (intervalIntegral_tendsto_integral (integrable_exp_neg_mul_sq hα)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop).const_mul _
  have hibp : ∀ R : ℕ, ∫ u in (-(R : ℝ))..(R : ℝ), u ^ 2 * Real.exp (-α * u ^ 2) =
      ((2 * α)⁻¹ * ∫ u in (-(R : ℝ))..(R : ℝ), Real.exp (-α * u ^ 2)) -
        ((R : ℝ) * Real.exp (-α * (R : ℝ) ^ 2)) / α := by
    intro R
    let uFn : ℝ → ℝ := fun x ↦ x
    let vFn : ℝ → ℝ := fun x ↦ -(2 * α)⁻¹ * Real.exp (-α * x ^ 2)
    have hu : ∀ x ∈ uIcc (-(R : ℝ)) (R : ℝ), HasDerivAt uFn 1 x := fun x _ ↦ hasDerivAt_id x
    have hv : ∀ x ∈ uIcc (-(R : ℝ)) (R : ℝ),
        HasDerivAt vFn (x * Real.exp (-α * x ^ 2)) x := fun x _ ↦ by
      dsimp only [vFn]
      have hd := (((hasDerivAt_pow 2 x).const_mul (-α)).exp).const_mul (-(2 * α)⁻¹)
      refine hd.congr_deriv ?_
      have hαne : α ≠ 0 := hα.ne'
      field_simp; ring
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (continuous_const.intervalIntegrable (-(R : ℝ)) (R : ℝ))
      ((by fun_prop : Continuous fun x : ℝ ↦ x * Real.exp (-α * x ^ 2)).intervalIntegrable
        (-(R : ℝ)) (R : ℝ))
    have hleft : ∫ x in (-(R : ℝ))..(R : ℝ), uFn x * (x * Real.exp (-α * x ^ 2)) =
        ∫ x in (-(R : ℝ))..(R : ℝ), x ^ 2 * Real.exp (-α * x ^ 2) :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp [uFn]; ring
    have hright : ∫ x in (-(R : ℝ))..(R : ℝ), (1 : ℝ) * vFn x =
        -((2 * α)⁻¹ * ∫ x in (-(R : ℝ))..(R : ℝ), Real.exp (-α * x ^ 2)) := by
      simp only [vFn, one_mul, neg_mul, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul]
    rw [hleft, hright] at hparts
    dsimp only [uFn, vFn] at hparts
    have hbdry : (R : ℝ) * (-(2 * α)⁻¹ * Real.exp (-α * (R : ℝ) ^ 2)) -
        -(R : ℝ) * (-(2 * α)⁻¹ * Real.exp (-α * (-(R : ℝ)) ^ 2)) =
        -((R : ℝ) * Real.exp (-α * (R : ℝ) ^ 2)) / α := by
      rw [neg_sq]
      have hαne : α ≠ 0 := hα.ne'
      field_simp; ring
    rw [hparts, hbdry]; ring
  have htail : Tendsto (fun R : ℕ ↦ ((R : ℝ) * Real.exp (-α * (R : ℝ) ^ 2)) / α)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (x * Real.exp (-α * x)) / α) atTop (𝓝 0) := by
      simpa [Real.rpow_one, zero_div] using
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 α hα).div_const α)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h1.comp tendsto_natCast_atTop_atTop) (fun R ↦ by positivity) (fun R ↦ ?_)
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp
    · simp only [Function.comp_apply]
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hexp_le : -α * (R : ℝ) ^ 2 ≤ -α * (R : ℝ) := by
        nlinarith [mul_nonneg hα.le (show 0 ≤ (R : ℝ) ^ 2 - (R : ℝ) by nlinarith)]
      refine div_le_div_of_nonneg_right ?_ hα.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Nat.cast_nonneg R)
  have hlim_rhs : Tendsto (fun R : ℕ ↦
      ((2 * α)⁻¹ * ∫ u in (-(R : ℝ))..(R : ℝ), Real.exp (-α * u ^ 2)) -
        ((R : ℝ) * Real.exp (-α * (R : ℝ) ^ 2)) / α)
      atTop (𝓝 ((2 * α)⁻¹ * Real.sqrt (Real.pi / α))) := by
    simpa only [sub_zero] using hlim0.sub htail
  simp_rw [hibp] at hlim
  exact tendsto_nhds_unique hlim hlim_rhs

private lemma integral_euclidean_norm_sq_mul_exp_neg_mul_norm_sq (d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-α * ‖x‖ ^ 2) * ‖x‖ ^ 2 =
      (d : ℝ) * (2 * α)⁻¹ * (Real.pi / α) ^ ((d : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ x : EuclideanSpace ℝ (Fin 0), Real.exp (-α * ‖x‖ ^ 2) * ‖x‖ ^ 2 = 0 := fun x ↦ by
      simp [Subsingleton.elim x 0]
    simp_rw [hzero]; simp
  · have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
        volume volume := PiLp.volume_preserving_toLp (Fin d)
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-α * ‖x‖ ^ 2) * ‖x‖ ^ 2).aestronglyMeasurable]
    have hsum : ∀ v : Fin d → ℝ,
        Real.exp (-α * ‖WithLp.toLp 2 v‖ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 =
          ∑ i : Fin d, ∏ j : Fin d,
            (if j = i then (v j) ^ 2 * Real.exp (-α * (v j) ^ 2)
             else Real.exp (-α * (v j) ^ 2)) := by
      intro v
      have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs]
      rw [hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      symm
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have herase : (∏ j ∈ Finset.univ.erase i,
          if j = i then (v j) ^ 2 * Real.exp (-α * (v j) ^ 2) else Real.exp (-α * (v j) ^ 2)) =
          ∏ j ∈ Finset.univ.erase i, Real.exp (-α * (v j) ^ 2) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.mp hj).1]
      rw [herase, mul_assoc,
        Finset.mul_prod_erase Finset.univ (fun j ↦ Real.exp (-α * (v j) ^ 2)) (Finset.mem_univ i),
        ← Real.exp_sum, mul_comm ((v i) ^ 2), Finset.mul_sum]
    simp_rw [hsum]
    have hint_i : ∀ i : Fin d, Integrable (fun v : Fin d → ℝ ↦
        ∏ j : Fin d, if j = i then (v j) ^ 2 * Real.exp (-α * (v j) ^ 2)
          else Real.exp (-α * (v j) ^ 2)) volume := by
      intro i
      change Integrable _ (Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)))
      refine Integrable.fintype_prod
        (f := fun (j : Fin d) (u : ℝ) ↦
          if j = i then u ^ 2 * Real.exp (-α * u ^ 2) else Real.exp (-α * u ^ 2)) fun j ↦ ?_
      by_cases hji : j = i
      · subst hji
        simpa [Real.rpow_two] using
          integrable_rpow_mul_exp_neg_mul_sq hα (by norm_num : (-1 : ℝ) < 2)
      · simpa [hji] using integrable_exp_neg_mul_sq hα
    rw [integral_finsetSum _ fun i _ ↦ hint_i i]
    have hterm_eq : ∀ i : Fin d,
        (∫ v : Fin d → ℝ, ∏ j : Fin d,
          if j = i then (v j) ^ 2 * Real.exp (-α * (v j) ^ 2) else Real.exp (-α * (v j) ^ 2)) =
          (2 * α)⁻¹ * (Real.pi / α) ^ ((d : ℝ) / 2) := by
      intro i
      change ∫ v : Fin d → ℝ, _ ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) = _
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
        (f := fun (j : Fin d) (u : ℝ) ↦
          if j = i then u ^ 2 * Real.exp (-α * u ^ 2) else Real.exp (-α * u ^ 2))]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, integral_sq_mul_exp_neg_mul_sq hα]
      have herase : (∏ j ∈ Finset.univ.erase i,
          ∫ u : ℝ, if j = i then u ^ 2 * Real.exp (-α * u ^ 2) else Real.exp (-α * u ^ 2)) =
          (Real.pi / α) ^ (((d - 1 : ℕ) : ℝ) / 2) := by
        have hprod1 : (∏ j ∈ Finset.univ.erase i,
            ∫ u : ℝ, if j = i then u ^ 2 * Real.exp (-α * u ^ 2) else Real.exp (-α * u ^ 2)) =
            ∏ _j ∈ Finset.univ.erase i, Real.sqrt (Real.pi / α) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
          exact integral_gaussian α
        rw [hprod1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (div_pos Real.pi_pos hα).le]
        congr 1; ring
      rw [herase, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add (div_pos Real.pi_pos hα)]
      congr 2
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hd
      rw [hd1]; ring
    simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private lemma tendsto_gaussian_norm_pow_ball_complement (d m : ℕ) {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
        ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
          ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2 / (4 * t)))
      (𝓝[>] 0) (𝓝 0) := by
  let C₀ : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) *
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ m * Real.exp (-(c / 8) * ‖x‖ ^ 2)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (Real.rpow_nonneg (by positivity) _) (integral_nonneg fun _ ↦
    by positivity)
  have hlim : Tendsto (fun t : ℝ ↦
      C₀ * (t ^ (-((d : ℝ) + (m : ℝ)) / 2) * Real.exp (-(c * δ ^ 2 / 8) / t)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (-((d : ℝ) + (m : ℝ)) / 2)
      (by positivity : 0 < c * δ ^ 2 / 8)).const_mul C₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    exact mul_nonneg (by positivity) (setIntegral_nonneg
      isOpen_ball.isClosed_compl.measurableSet fun _ _ ↦ by positivity)
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
    have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2 / (4 * t))) volume := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        integrable_euclidean_norm_pow_mul_exp_neg_mul_norm_sq d m (α := c / (4 * t)) (by positivity)
    have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(c * δ ^ 2 / 8) / t) * (‖x‖ ^ m * Real.exp (-(c / 8) * ‖x‖ ^ 2))) volume :=
      (integrable_euclidean_norm_pow_mul_exp_neg_mul_norm_sq d m (by positivity)).const_mul _
    have hbound : ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
        ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2 / (4 * t)) ≤
        Real.exp (-(c * δ ^ 2 / 8) / t) *
          ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ m * Real.exp (-(c / 8) * ‖x‖ ^ 2) := by
      rw [← integral_const_mul]
      calc ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
            ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2 / (4 * t))
          ≤ ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
              Real.exp (-(c * δ ^ 2 / 8) / t) * (‖x‖ ^ m * Real.exp (-(c / 8) * ‖x‖ ^ 2)) := by
            refine setIntegral_mono_on hint_lhs.integrableOn hint_rhs.integrableOn
              isOpen_ball.isClosed_compl.measurableSet fun x hx ↦ ?_
            rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
            have hsq : δ ^ 2 ≤ ‖x‖ ^ 2 := (sq_le_sq₀ hδ.le (norm_nonneg x)).mpr hx
            have h1 : -c * ‖x‖ ^ 2 / (8 * t) ≤ -(c * δ ^ 2 / 8) / t := by
              rw [div_le_div_iff₀ (by positivity) ht0]
              nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hsq)]
            have h2 : -c * ‖x‖ ^ 2 / (8 * t) ≤ -(c / 8) * ‖x‖ ^ 2 := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith [mul_nonneg hc.le (sq_nonneg ‖x‖)]
            calc ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2 / (4 * t))
                ≤ ‖x‖ ^ m * Real.exp (-(c * δ ^ 2 / 8) / t + -(c / 8) * ‖x‖ ^ 2) := by
                  gcongr; linarith [show -c * ‖x‖ ^ 2 / (4 * t) =
                    -c * ‖x‖ ^ 2 / (8 * t) + -c * ‖x‖ ^ 2 / (8 * t) by ring]
              _ = _ := by rw [Real.exp_add]; ring
        _ ≤ _ := setIntegral_le_integral hint_rhs (ae_of_all _ fun _ ↦ by positivity)
    have hsplit : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) =
        (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-((d : ℝ) + (m : ℝ)) / 2) := by
      rw [Real.mul_rpow (by positivity) ht0.le, mul_assoc, ← Real.rpow_add ht0]
      congr 2; ring
    rw [hsplit]
    dsimp only [C₀]
    calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-((d : ℝ) + (m : ℝ)) / 2) * _
        ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-((d : ℝ) + (m : ℝ)) / 2) *
            (Real.exp (-(c * δ ^ 2 / 8) / t) *
              ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ m * Real.exp (-(c / 8) * ‖x‖ ^ 2)) := by
          gcongr
      _ = _ := by ring

/-- Limiting normalized Gaussian moment on $\mathbb{R}^d$: $1$ for $m = 0$ and $2d$ for $m = 2$. -/
@[expose] def gaussMomentLimit (d m : ℕ) : ℝ :=
  if m = 0 then 1 else 2 * (d : ℝ)

theorem gaussMomentLimit_def (d m : ℕ) :
    gaussMomentLimit d m = if m = 0 then 1 else 2 * (d : ℝ) := rfl

@[simp]
theorem gaussMomentLimit_zero (d : ℕ) : gaussMomentLimit d 0 = 1 := rfl

@[simp]
theorem gaussMomentLimit_two (d : ℕ) : gaussMomentLimit d 2 = 2 * (d : ℝ) := rfl

lemma tendsto_gaussian_norm_pow_ball (d m : ℕ) (hm : m = 0 ∨ m = 2) {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2 / (4 * t)))
      (𝓝[>] 0) (𝓝 (gaussMomentLimit d m * c ^ (-((d : ℝ) + (m : ℝ)) / 2))) := by
  have hfull : ∀ t : ℝ, 0 < t →
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
        ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2 / (4 * t)) =
      gaussMomentLimit d m * c ^ (-((d : ℝ) + (m : ℝ)) / 2) := by
    intro t ht
    have hdiv : Real.pi / (c / (4 * t)) = (4 * Real.pi * t) * c⁻¹ := by field_simp
    rcases hm with rfl | rfl
    · have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 0 * Real.exp (-c * ‖x‖ ^ 2 / (4 * t))) =
          fun x ↦ Real.exp (-(c / (4 * t)) * ‖x‖ ^ 2) := by ext x; simp [div_eq_mul_inv]; ring
      rw [heq, integral_euclidean_exp_neg_mul_norm_sq d (by positivity), hdiv,
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le,
        ← Real.rpow_neg hc.le]
      simp only [gaussMomentLimit_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
        mul_one, add_zero]
      rw [← mul_assoc, ← Real.rpow_add (by positivity : 0 < 4 * Real.pi * t), neg_div,
        neg_add_cancel, Real.rpow_zero, one_mul]
    · have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2 / (4 * t))) =
          fun x ↦ Real.exp (-(c / (4 * t)) * ‖x‖ ^ 2) * ‖x‖ ^ 2 := by
        ext x; rw [mul_comm (‖x‖ ^ 2)]; congr 2; ring
      have h2 : (2 * (c / (4 * t)))⁻¹ = 2 * t * c⁻¹ := by
        have hcne : c ≠ 0 := hc.ne'; have htne : t ≠ 0 := ht.ne'; field_simp; ring
      rw [heq, integral_euclidean_norm_sq_mul_exp_neg_mul_norm_sq d (by positivity), hdiv, h2,
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le,
        ← Real.rpow_neg hc.le]
      have ht2 : t ^ (-((2 : ℕ) : ℝ) / 2) = t⁻¹ := by
        norm_num; exact Real.rpow_neg_one t
      have hc_exp : c ^ (-((d : ℝ) + ((2 : ℕ) : ℝ)) / 2) = c ^ (-((d : ℝ) / 2)) * c⁻¹ := by
        rw [show -((d : ℝ) + ((2 : ℕ) : ℝ)) / 2 = -((d : ℝ) / 2) + (-1 : ℝ) by norm_num; ring,
          Real.rpow_add hc, Real.rpow_neg_one]
      have h4pi : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (4 * Real.pi * t) ^ ((d : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity : 0 < 4 * Real.pi * t), neg_div, neg_add_cancel,
          Real.rpow_zero]
      simp only [gaussMomentLimit_two]
      rw [ht2, hc_exp]
      calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t⁻¹ *
            ((d : ℝ) * (2 * t * c⁻¹) *
              ((4 * Real.pi * t) ^ ((d : ℝ) / 2) * c ^ (-((d : ℝ) / 2))))
          = 2 * (d : ℝ) * (((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
              (4 * Real.pi * t) ^ ((d : ℝ) / 2)) * (t⁻¹ * t) *
              (c ^ (-((d : ℝ) / 2)) * c⁻¹)) := by
            ring
        _ = 2 * (d : ℝ) * (1 * 1 * (c ^ (-((d : ℝ) / 2)) * c⁻¹)) := by
            rw [h4pi, inv_mul_cancel₀ ht.ne']
        _ = 2 * (d : ℝ) * (c ^ (-((d : ℝ) / 2)) * c⁻¹) := by ring
  have hconst : Tendsto (fun t : ℝ ↦ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2 / (4 * t)))
      (𝓝[>] 0) (𝓝 (gaussMomentLimit d m * c ^ (-((d : ℝ) + (m : ℝ)) / 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (hfull t ht).symm
  have hdiff := hconst.sub (tendsto_gaussian_norm_pow_ball_complement d m hc hδ)
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2 / (4 * t))) volume := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      integrable_euclidean_norm_pow_mul_exp_neg_mul_norm_sq d m (α := c / (4 * t)) (by positivity)
  rw [← mul_sub, ← integral_add_compl isOpen_ball.measurableSet hint, add_sub_cancel_right]

lemma integrable_sphere_mul_heatKernelUnnorm (d : ℕ) (t : ℝ)
    {g : RotorSphere (d + 1) → ℝ} (hg : Continuous g) :
    Integrable (fun τ : RotorSphere (d + 1) ↦
      g τ * heatKernelUnnorm d t (northPole d) τ) (rotorSphereMeasure (d + 1)) := by
  have hc : Continuous (fun τ : RotorSphere (d + 1) ↦
      g τ * heatKernelUnnorm d t (northPole d) τ) := by
    simp only [heatKernelUnnorm_def]; fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun τ ↦ hC τ trivial)

private lemma integrableOn_hemisphere_weight (d : ℕ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2))
      (Metric.ball 0 1) := by
  by_contra hnot
  have h1 := setIntegral_hemisphere_eq_ball d (northPole d) (fun _ ↦ 1)
  simp only [one_mul] at h1
  rw [integral_undef hnot, mul_zero, setIntegral_const, smul_eq_mul, mul_one] at h1
  have hzero : (rotorSphereMeasure (d + 1)) (openHemisphere d (northPole d)) = 0 := by
    rw [measureReal_def] at h1
    exact ((ENNReal.toReal_eq_zero_iff
      ((rotorSphereMeasure (d + 1)) (openHemisphere d (northPole d)))).mp h1).resolve_right
      (measure_ne_top _ _)
  have hzero_all : ∀ σ : RotorSphere (d + 1),
      (rotorSphereMeasure (d + 1)) (openHemisphere d σ) = 0 := by
    intro σ
    let T := poleAlign d σ
    let φ : RotorSphere (d + 1) → RotorSphere (d + 1) :=
      Subtype.map T (fun x hx ↦ by simpa using hx)
    have hmap : (rotorSphereMeasure (d + 1)).map φ = rotorSphereMeasure (d + 1) := by
      rw [rotorSphereMeasure_def]; exact T.map_uniformSphereMeasure
    have hpre : φ ⁻¹' openHemisphere d σ = openHemisphere d (northPole d) := by
      ext τ
      simp only [φ, mem_preimage]
      change 0 < ⟪(σ : EuclideanSpace ℝ (Fin (d + 1))), T (τ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ↔
        0 < ⟪(northPole d : EuclideanSpace ℝ (Fin (d + 1))),
          (τ : EuclideanSpace ℝ (Fin (d + 1)))⟫
      rw [← poleAlign_northPole d σ, T.inner_map_map]
    rw [← hmap, Measure.map_apply (T.continuous.measurable.subtype_map _)
      (measurableSet_openHemisphere d σ), hpre, hzero]
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun σ : RotorSphere (d + 1) ↦ Metric.ball σ 1)
    (fun _ ↦ isOpen_ball) (fun σ _ ↦ mem_iUnion.mpr ⟨σ, mem_ball_self zero_lt_one⟩)
  have huniv_zero : (rotorSphereMeasure (d + 1)) univ = 0 := by
    rw [← nonpos_iff_eq_zero]
    calc (rotorSphereMeasure (d + 1)) univ
        ≤ (rotorSphereMeasure (d + 1)) (⋃ σ ∈ s, Metric.ball σ 1) := measure_mono hs
      _ ≤ ∑ σ ∈ s, (rotorSphereMeasure (d + 1)) (Metric.ball σ 1) := measure_biUnion_finset_le s _
      _ ≤ ∑ σ ∈ s, (rotorSphereMeasure (d + 1)) (openHemisphere d σ) := by
          refine Finset.sum_le_sum fun σ _ ↦ measure_mono fun τ hτ ↦ ?_
          rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hτ
          change 0 < ⟪(σ : EuclideanSpace ℝ (Fin (d + 1))), (τ : EuclideanSpace ℝ (Fin (d + 1)))⟫
          have hsq : ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
              (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 < 1 := by
            nlinarith [norm_nonneg ((τ : EuclideanSpace ℝ (Fin (d + 1))) -
              (σ : EuclideanSpace ℝ (Fin (d + 1))))]
          rw [norm_sub_rev, norm_sub_sq_real, norm_eq_of_mem_sphere σ,
            norm_eq_of_mem_sphere τ] at hsq
          linarith
      _ = 0 := by simp [hzero_all]
  simp at huniv_zero

lemma integrableOn_hemisphere_norm_pow_kernel_weight (d m : ℕ) (σ : RotorSphere (d + 1))
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        Real.exp (-‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
        (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2))
      (Metric.ball 0 1) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
        (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
      Real.exp (-‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
        (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
      (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) =
      fun x ↦ (‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
        (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
      Real.exp (-‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
        (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t))) *
      (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) := by ext x; ring
  rw [heq]
  refine (integrableOn_hemisphere_weight d).bdd_mul (c := 2 ^ m) ?_
    (ae_of_all _ fun x ↦ ?_)
  · have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        Real.exp (-‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t))) (Metric.ball 0 1) := by
      refine (Continuous.continuousOn (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖(Real.sqrt (1 - ‖x‖ ^ 2) • (σ : EuclideanSpace ℝ (Fin (d + 1))) +
          embedOrth d σ x) - (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        Real.exp (-‖(Real.sqrt (1 - ‖x‖ ^ 2) • (σ : EuclideanSpace ℝ (Fin (d + 1))) +
          embedOrth d σ x) - (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)))).congr ?_
      intro x hx; dsimp only; rw [coe_hemisphereChart_of_mem_ball d σ hx]
    exact hcont.aestronglyMeasurable isOpen_ball.measurableSet
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (Real.exp_nonneg _))]
    have hle2 : ‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
        (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 2 := by
      calc _ ≤ ‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1)))‖ +
              ‖(σ : EuclideanSpace ℝ (Fin (d + 1)))‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_eq_of_mem_sphere _, norm_eq_of_mem_sphere σ]; norm_num
    have hexp1 : Real.exp (-‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
        (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    calc ‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
            (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
          Real.exp (-‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
            (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t))
        ≤ 2 ^ m * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hle2 m) hexp1
            (Real.exp_nonneg _) (by positivity)
      _ = 2 ^ m := mul_one _

lemma hemisphere_integrand_bounds (d : ℕ) {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 δ) :
    ‖x‖ ^ 2 ≤ ‖(hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) -
        (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 ∧
    ‖(hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) -
        (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 ≤ (1 + δ ^ 2) * ‖x‖ ^ 2 ∧
    Real.exp (-(1 + δ ^ 2) * ‖x‖ ^ 2 / (4 * t)) ≤
      Real.exp (-‖(hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) -
        (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) ∧
    Real.exp (-‖(hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) -
        (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) ≤
      Real.exp (-1 * ‖x‖ ^ 2 / (4 * t)) ∧
    1 ≤ (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) ∧
    (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) ≤ (1 - δ ^ 2) ^ (-(1 : ℝ) / 2) := by
  have hx1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Metric.ball_subset_ball hδ1.le hx
  have hxδ : ‖x‖ < δ := mem_ball_zero_iff.mp hx
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h1δ : 0 < 1 - δ ^ 2 := by nlinarith
  have hchord := norm_sub_hemisphere_sq d (northPole d) hx1
  have hge : ‖x‖ ^ 2 ≤ ‖(hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) -
      (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 := by
    rw [hchord.1, hchord.2]
    calc ‖x‖ ^ 2 = ‖x‖ ^ 2 * (1 + 0) := by ring
      _ ≤ ‖x‖ ^ 2 * (1 + ‖x‖ ^ 2 * (Real.sqrt (1 - ‖x‖ ^ 2) + 1)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_right (by positivity : (0 : ℝ) ≤ _) (1 : ℝ)) (sq_nonneg ‖x‖)
  have hle : ‖(hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) -
      (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 ≤ (1 + δ ^ 2) * ‖x‖ ^ 2 := by
    rw [hchord.1, hchord.2, mul_comm (1 + δ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ‖x‖)
    have hinv : (Real.sqrt (1 - ‖x‖ ^ 2) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Real.sqrt_nonneg (1 - ‖x‖ ^ 2)])
    have hinv_sq : (Real.sqrt (1 - ‖x‖ ^ 2) + 1)⁻¹ ^ 2 ≤ 1 := by
      nlinarith [inv_nonneg.mpr (by linarith [Real.sqrt_nonneg (1 - ‖x‖ ^ 2)] :
        0 ≤ Real.sqrt (1 - ‖x‖ ^ 2) + 1)]
    have hx_sq : ‖x‖ ^ 2 ≤ δ ^ 2 := (sq_le_sq₀ (norm_nonneg x) hδ0.le).mpr hxδ.le
    nlinarith [sq_nonneg ‖x‖]
  have hx_sq : ‖x‖ ^ 2 ≤ δ ^ 2 := (sq_le_sq₀ (norm_nonneg x) hδ0.le).mpr hxδ.le
  refine ⟨hge, hle, ?_, ?_, ?_, ?_⟩
  · rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [neg_div, Real.rpow_neg h1x.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos h1x _)).mpr
      (Real.rpow_le_one h1x.le (sub_le_self 1 (sq_nonneg ‖x‖)) (by norm_num))
  · rw [neg_div, Real.rpow_neg h1x.le, Real.rpow_neg h1δ.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1δ _)
      (Real.rpow_le_rpow h1δ.le (sub_le_sub_left hx_sq 1) (by norm_num))

lemma sphere_integral_norm_pow_eq (d m : ℕ) {δ t : ℝ} (hδ1 : δ < 1) (ht : 0 < t) :
    sphereArea d * ∫ τ : RotorSphere (d + 1),
        ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
          (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1) =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ‖(hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) -
          (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        Real.exp (-‖(hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) -
          (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
        (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) +
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ‖(hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) -
          (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        Real.exp (-‖(hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) -
          (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
        (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) +
      sphereArea d * ∫ τ in (openHemisphere d (northPole d))ᶜ,
        ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
          (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1) := by
  let e₀ := northPole d
  have hint_full := integrable_sphere_mul_heatKernelUnnorm d t
    (g := fun τ : RotorSphere (d + 1) ↦
      ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) - (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m)
    (by fun_prop)
  have hint_ball1 := integrableOn_hemisphere_norm_pow_kernel_weight d m e₀ ht
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := Metric.ball_subset_ball hδ1.le
  have hball_eq : sphereArea d * ∫ τ in openHemisphere d e₀,
      ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) - (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        heatKernelUnnorm d t e₀ τ ∂rotorSphereMeasure (d + 1) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        Real.exp (-‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
        (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
    rw [setIntegral_hemisphere_eq_ball d e₀ (fun τ ↦
        ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) - (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
          heatKernelUnnorm d t e₀ τ), ← mul_assoc,
      mul_inv_cancel₀ (sphereArea_pos d).ne', one_mul]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ ?_
    simp only [heatKernelUnnorm_def, norm_sub_rev (e₀ : EuclideanSpace ℝ (Fin (d + 1)))]
  have hsplit := setIntegral_union disjoint_sdiff_self_right
    (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
    (hint_ball1.mono_set hsub) (hint_ball1.mono_set sdiff_subset)
  rw [union_sdiff_self, union_eq_right.mpr hsub] at hsplit
  rw [← integral_add_compl (measurableSet_openHemisphere d e₀) hint_full, mul_add, hball_eq,
    hsplit]

lemma tendsto_sphere_compl_norm_pow (d m : ℕ) (s : ℝ) :
    Tendsto (fun t : ℝ ↦ sphereArea d * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ s *
        ∫ τ in (openHemisphere d (northPole d))ᶜ,
          ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
            (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
          heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1))
      (𝓝[>] 0) (𝓝 0) := by
  let μ := rotorSphereMeasure (d + 1)
  let e₀ := northPole d
  have hAd : 0 < sphereArea d := sphereArea_pos d
  have hlim0 : Tendsto (fun t : ℝ ↦ 2 ^ m * sphereArea d * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      (t ^ (-(d : ℝ) / 2 + s) * Real.exp (-(1 / 2 : ℝ) / t))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (-(d : ℝ) / 2 + s)
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    exact mul_nonneg (by positivity) (setIntegral_nonneg
      (measurableSet_openHemisphere d e₀).compl fun _ _ ↦
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (heatKernelUnnorm_nonneg d t e₀ _))
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hint_c := integrable_sphere_mul_heatKernelUnnorm d t
      (g := fun τ : RotorSphere (d + 1) ↦
        ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) - (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m)
      (by fun_prop)
    have hbound : ∫ τ in (openHemisphere d e₀)ᶜ,
        ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) - (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
          heatKernelUnnorm d t e₀ τ ∂μ ≤ 2 ^ m * Real.exp (-(1 / 2 : ℝ) / t) := by
      calc _ ≤ ∫ _τ in (openHemisphere d e₀)ᶜ, 2 ^ m * Real.exp (-(1 / 2 : ℝ) / t) ∂μ := by
            refine setIntegral_mono_on hint_c.integrableOn
              (integrableOn_const (hs := measure_ne_top μ _))
              (measurableSet_openHemisphere d e₀).compl fun τ hτ ↦ ?_
            rw [mem_compl_iff] at hτ
            change ¬ 0 < ⟪(e₀ : EuclideanSpace ℝ (Fin (d + 1))),
              (τ : EuclideanSpace ℝ (Fin (d + 1)))⟫ at hτ
            rw [not_lt] at hτ
            have hle2 : ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
                (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 2 := by
              calc _ ≤ ‖(τ : EuclideanSpace ℝ (Fin (d + 1)))‖ +
                      ‖(e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ := norm_sub_le _ _
                _ = 2 := by rw [norm_eq_of_mem_sphere τ, norm_eq_of_mem_sphere e₀]; norm_num
            have hge2 : 2 ≤ ‖(e₀ : EuclideanSpace ℝ (Fin (d + 1))) -
                (τ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 := by
              rw [norm_sub_sq_real, norm_eq_of_mem_sphere e₀, norm_eq_of_mem_sphere τ]; linarith
            refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hle2 m) ?_
              (heatKernelUnnorm_nonneg d t e₀ τ) (by positivity)
            rw [heatKernelUnnorm_def, Real.exp_le_exp, div_le_div_iff₀ (by positivity) ht]
            nlinarith
        _ = 2 ^ m * Real.exp (-(1 / 2 : ℝ) / t) * μ.real (openHemisphere d e₀)ᶜ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ 2 ^ m * Real.exp (-(1 / 2 : ℝ) / t) * 1 := by
            gcongr; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        _ = 2 ^ m * Real.exp (-(1 / 2 : ℝ) / t) := mul_one _
    have hsplit : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ s =
        (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2 + s) := by
      rw [Real.mul_rpow (by positivity) ht.le, mul_assoc, ← Real.rpow_add ht]
    rw [mul_assoc (sphereArea d), hsplit]
    calc sphereArea d * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2 + s)) *
          ∫ τ in (openHemisphere d e₀)ᶜ, ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
            (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m * heatKernelUnnorm d t e₀ τ ∂μ
        ≤ sphereArea d * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2 + s)) *
            (2 ^ m * Real.exp (-(1 / 2 : ℝ) / t)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 2 ^ m * sphereArea d * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
            (t ^ (-(d : ℝ) / 2 + s) * Real.exp (-(1 / 2 : ℝ) / t)) := by ring

lemma tendsto_hemisphere_annulus_norm_pow (d m : ℕ) (s : ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun t : ℝ ↦ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ s *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          ‖(hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) -
            (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
          Real.exp (-‖(hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) -
            (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
          (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2))
      (𝓝[>] 0) (𝓝 0) := by
  let e₀ := northPole d
  let W : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
    (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)
  have hlim0 : Tendsto (fun t : ℝ ↦ 2 ^ m * (4 * Real.pi) ^ (-(d : ℝ) / 2) * W *
      (t ^ (-(d : ℝ) / 2 + s) * Real.exp (-(δ ^ 2 / 4) / t))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (-(d : ℝ) / 2 + s)
      (by positivity : 0 < δ ^ 2 / 4)).const_mul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    refine mul_nonneg (by positivity) (setIntegral_nonneg
      (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) fun x hx ↦
        mul_nonneg (by positivity) (Real.rpow_nonneg
          (by have := mem_ball_zero_iff.mp hx.1; nlinarith [norm_nonneg x]) _))
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hint_b := integrableOn_hemisphere_norm_pow_kernel_weight d m e₀ ht
    have hbound : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        Real.exp (-‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
        (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) ≤ (2 ^ m * Real.exp (-(δ ^ 2 / 4) / t)) * W := by
      rw [← integral_const_mul]
      calc _ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
              Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
              (2 ^ m * Real.exp (-(δ ^ 2 / 4) / t)) * (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
            refine setIntegral_mono_on (hint_b.mono_set sdiff_subset)
              (((integrableOn_hemisphere_weight d).mono_set sdiff_subset).const_mul _)
              (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) fun x hx ↦ ?_
            have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx.1
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by nlinarith [norm_nonneg x]) _)
            have hle2 : ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
                (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 2 := by
              calc _ ≤ ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1)))‖ +
                      ‖(e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ := norm_sub_le _ _
                _ = 2 := by rw [norm_eq_of_mem_sphere _, norm_eq_of_mem_sphere e₀]; norm_num
            have hxδ : δ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx.2
            have hchord := norm_sub_hemisphere_sq d e₀ hx.1
            have hge : δ ^ 2 ≤ ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
                (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 := by
              rw [hchord.1, hchord.2]
              calc δ ^ 2 ≤ ‖x‖ ^ 2 := (sq_le_sq₀ hδ0.le (norm_nonneg x)).mpr hxδ
                _ = ‖x‖ ^ 2 * (1 + 0) := by ring
                _ ≤ ‖x‖ ^ 2 * (1 + ‖x‖ ^ 2 * (Real.sqrt (1 - ‖x‖ ^ 2) + 1)⁻¹ ^ 2) :=
                    mul_le_mul_of_nonneg_left
                      (add_le_add_right (by positivity : (0 : ℝ) ≤ _) (1 : ℝ)) (sq_nonneg ‖x‖)
            refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hle2 m)
              ?_ (Real.exp_nonneg _) (by positivity)
            rw [Real.exp_le_exp, div_le_div_iff₀ (by positivity) ht]; nlinarith
        _ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
              (2 ^ m * Real.exp (-(δ ^ 2 / 4) / t)) * (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
            refine setIntegral_mono_set ((integrableOn_hemisphere_weight d).const_mul _)
              ?_ (Eventually.of_forall sdiff_subset)
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
            have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
            exact mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith [norm_nonneg x]) _)
    have hsplit : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ s =
        (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2 + s) := by
      rw [Real.mul_rpow (by positivity) ht.le, mul_assoc, ← Real.rpow_add ht]
    rw [hsplit]
    calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2 + s) * _
        ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2 + s) *
            ((2 ^ m * Real.exp (-(δ ^ 2 / 4) / t)) * W) := by gcongr
      _ = 2 ^ m * (4 * Real.pi) ^ (-(d : ℝ) / 2) * W *
            (t ^ (-(d : ℝ) / 2 + s) * Real.exp (-(δ ^ 2 / 4) / t)) := by ring

/-- Small-time asymptotic of normalized spherical moments
$A_d (4\pi t)^{-d/2} t^{-m/2} \int_{\mathbb{S}^d} \|\tau - e_0\|^m
e^{-\|\tau - e_0\|^2/(4t)} \, d\sigma(\tau) \to \mu_{d,m}$ as $t \to 0^+$ for $d \ge 1$ and
$m \in \{0, 2\}$. -/
theorem tendsto_sphereArea_mul_integral_norm_pow_heatKernelUnnorm
    (d m : ℕ) (hd : 1 ≤ d) (hm : m = 0 ∨ m = 2) :
    Tendsto (fun t : ℝ ↦ sphereArea d * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
        ∫ τ : RotorSphere (d + 1),
          ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
            (northPole d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
          heatKernelUnnorm d t (northPole d) τ ∂rotorSphereMeasure (d + 1))
      (𝓝[>] 0) (𝓝 (gaussMomentLimit d m)) := by
  let L : ℝ := gaussMomentLimit d m
  have h1L : 1 ≤ L := by
    dsimp only [L, gaussMomentLimit]
    rcases hm with rfl | rfl
    · simp
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      simp; linarith
  have hL_pos : 0 < L := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  have hη1 : η ≤ 1 := min_le_right ε 1
  have hηε : η ≤ ε := min_le_left ε 1
  let e₀ := northPole d
  have h_up : Tendsto (fun δ : ℝ ↦
      (1 + δ ^ 2) ^ (m / 2) * (1 - δ ^ 2) ^ (-(1 : ℝ) / 2)) (𝓝 0) (𝓝 1) := by
    have hc : ContinuousAt (fun δ : ℝ ↦
        (1 + δ ^ 2) ^ (m / 2) * (1 - δ ^ 2) ^ (-(1 : ℝ) / 2)) 0 :=
      ((Continuous.continuousAt (continuous_const.add (continuous_pow 2))).pow (m / 2)).mul
        ((Continuous.continuousAt (continuous_const.sub (continuous_pow 2))).rpow_const
          (Or.inl (by norm_num)))
    simpa using hc.tendsto
  have h_lo : Tendsto (fun δ : ℝ ↦ (1 + δ ^ 2) ^ (-((d : ℝ) + (m : ℝ)) / 2)) (𝓝 0) (𝓝 1) := by
    have hc : ContinuousAt (fun δ : ℝ ↦ (1 + δ ^ 2) ^ (-((d : ℝ) + (m : ℝ)) / 2)) 0 :=
      (Continuous.continuousAt (continuous_const.add (continuous_pow 2))).rpow_const
        (Or.inl (by norm_num))
    simpa using hc.tendsto
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp h_up (η / (8 * L)) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhds_nhds.mp h_lo (η / (8 * L)) (by positivity)
  let δ : ℝ := min (1 / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ha_pos : 0 < 1 + δ ^ 2 := by positivity
  have hb_lt : (1 + δ ^ 2) ^ (m / 2) * (1 - δ ^ 2) ^ (-(1 : ℝ) / 2) < 1 + η / (8 * L) := by
    have hd1 : dist δ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
    have hdist := hδ₁ hd1; rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).2]
  have ha_gt : 1 - η / (8 * L) < (1 + δ ^ 2) ^ (-((d : ℝ) + (m : ℝ)) / 2) := by
    have hd2 : dist δ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂_pos))
    have hdist := hδ₂ hd2; rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).1]
  have h_compl_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |sphereArea d * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
        ∫ τ in (openHemisphere d e₀)ᶜ, ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
          heatKernelUnnorm d t e₀ τ ∂rotorSphereMeasure (d + 1)| < ε / 4 := by
    filter_upwards [(Metric.tendsto_nhds.mp
      (tendsto_sphere_compl_norm_pow d m (-(m : ℝ) / 2))) (ε / 4) (by linarith)] with t ht
    simpa [Real.dist_eq] using ht
  have h_ann_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |(4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
            (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
          Real.exp (-‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
            (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
          (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)| < ε / 4 := by
    filter_upwards [(Metric.tendsto_nhds.mp
      (tendsto_hemisphere_annulus_norm_pow d m (-(m : ℝ) / 2) hδ_pos hδ_lt_one))
      (ε / 4) (by linarith)] with t ht
    simpa [Real.dist_eq] using ht
  have h_gauss_a : ∀ᶠ t : ℝ in 𝓝[>] 0,
      L * (1 + δ ^ 2) ^ (-((d : ℝ) + (m : ℝ)) / 2) - η / 8 <
        (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
            ‖x‖ ^ m * Real.exp (-(1 + δ ^ 2) * ‖x‖ ^ 2 / (4 * t)) := by
    filter_upwards [(Metric.tendsto_nhds.mp (tendsto_gaussian_norm_pow_ball d m hm ha_pos hδ_pos))
      (η / 8) (by linarith)] with t ht
    rw [Real.dist_eq] at ht; linarith [(abs_lt.mp ht).1]
  have h_gauss_1 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          ‖x‖ ^ m * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t)) < L + η / 8 := by
    filter_upwards
      [(Metric.tendsto_nhds.mp (tendsto_gaussian_norm_pow_ball d m hm zero_lt_one hδ_pos))
      (η / 8) (by linarith)] with t ht
    rw [Real.dist_eq, Real.one_rpow, mul_one] at ht; linarith [(abs_lt.mp ht).2]
  filter_upwards [self_mem_nhdsWithin, h_compl_ev, h_ann_ev, h_gauss_a, h_gauss_1] with
    t (ht : 0 < t) hce hae hga hg1
  rw [Real.dist_eq, abs_lt]
  have hsub_ball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := Metric.ball_subset_ball hδ_lt_one.le
  have hint_ball1 := integrableOn_hemisphere_norm_pow_kernel_weight d m e₀ ht
  have hint_a : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ m * Real.exp (-(1 + δ ^ 2) * ‖x‖ ^ 2 / (4 * t))) (Metric.ball 0 δ) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ m * Real.exp (-(1 + δ ^ 2) * ‖x‖ ^ 2 / (4 * t))) =
        fun x ↦ ‖x‖ ^ m * Real.exp (-((1 + δ ^ 2) / (4 * t)) * ‖x‖ ^ 2) := by ext x; congr 2; ring
    rw [heq]
    exact (integrable_euclidean_norm_pow_mul_exp_neg_mul_norm_sq d m (by positivity)).integrableOn
  have hint_1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ m * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))) (Metric.ball 0 δ) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ m * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))) =
        fun x ↦ ‖x‖ ^ m * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by ext x; congr 2; ring
    rw [heq]
    exact (integrable_euclidean_norm_pow_mul_exp_neg_mul_norm_sq d m (by positivity)).integrableOn
  have hsand_lo :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ‖x‖ ^ m * Real.exp (-(1 + δ ^ 2) * ‖x‖ ^ 2 / (4 * t))) ≤
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        Real.exp (-‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
        (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) := by
    refine setIntegral_mono_on hint_a (hint_ball1.mono_set hsub_ball) isOpen_ball.measurableSet
      fun x hx ↦ ?_
    obtain ⟨hge, _, h3, _, h5, _⟩ := hemisphere_integrand_bounds d hδ_pos hδ_lt_one ht hx
    have h1 : ‖x‖ ^ m ≤ ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
        (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m := by
      rcases hm with rfl | rfl
      · simp
      · simpa using hge
    calc ‖x‖ ^ m * Real.exp (-(1 + δ ^ 2) * ‖x‖ ^ 2 / (4 * t))
        = (‖x‖ ^ m * Real.exp (-(1 + δ ^ 2) * ‖x‖ ^ 2 / (4 * t))) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul (mul_le_mul h1 h3 (Real.exp_nonneg _) (pow_nonneg (norm_nonneg _) _))
          h5 zero_le_one (by positivity)
  have hsand_hi :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        Real.exp (-‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
        (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) ≤
      ((1 + δ ^ 2) ^ (m / 2) * (1 - δ ^ 2) ^ (-(1 : ℝ) / 2)) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          ‖x‖ ^ m * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_ball1.mono_set hsub_ball) (hint_1.const_mul _)
      isOpen_ball.measurableSet fun x hx ↦ ?_
    obtain ⟨_, hle, _, h4, _, h6⟩ := hemisphere_integrand_bounds d hδ_pos hδ_lt_one ht hx
    have h2 : ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
        (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m ≤ (1 + δ ^ 2) ^ (m / 2) * ‖x‖ ^ m := by
      rcases hm with rfl | rfl
      · simp
      · simpa using hle
    have h1x : 0 ≤ 1 - ‖x‖ ^ 2 := by
      have := mem_ball_zero_iff.mp (hsub_ball hx); nlinarith [norm_nonneg x]
    calc _ ≤ ((1 + δ ^ 2) ^ (m / 2) * ‖x‖ ^ m * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))) *
            (1 - δ ^ 2) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul h2 h4 (Real.exp_nonneg _) (by positivity))
            h6 (Real.rpow_nonneg h1x _) (by positivity)
      _ = _ := by ring
  have hpre_pos : 0 ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) := by positivity
  have htot : sphereArea d * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
      ∫ τ, ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
        (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m * heatKernelUnnorm d t e₀ τ
        ∂rotorSphereMeasure (d + 1) =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
            (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
          Real.exp (-‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
            (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
          (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) +
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
            (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
          Real.exp (-‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
            (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
          (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) +
      sphereArea d * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
        ∫ τ in (openHemisphere d e₀)ᶜ, ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m * heatKernelUnnorm d t e₀ τ
          ∂rotorSphereMeasure (d + 1) := by
    have hsp := sphere_integral_norm_pow_eq d m hδ_lt_one ht
    dsimp only [e₀]
    linear_combination ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2)) * hsp
  rw [htot]
  have h1_lo : L - ε / 2 < (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        Real.exp (-‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
        (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsand_lo hpre_pos
    have hL_eta : L * (η / (8 * L)) = η / 8 := by field_simp
    nlinarith
  have h1_hi : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ m *
        Real.exp (-‖(hemisphereChart d e₀ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (e₀ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) *
        (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) < L + ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsand_hi hpre_pos
    have h0_le : 0 ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          ‖x‖ ^ m * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t)) :=
      mul_nonneg hpre_pos (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ by positivity)
    have hb_nonneg : 0 ≤ (1 + δ ^ 2) ^ (m / 2) * (1 - δ ^ 2) ^ (-(1 : ℝ) / 2) :=
      mul_nonneg (pow_nonneg ha_pos.le _) (Real.rpow_nonneg (by nlinarith) _)
    have hprod_lt : ((1 + δ ^ 2) ^ (m / 2) * (1 - δ ^ 2) ^ (-(1 : ℝ) / 2)) *
        ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
            ‖x‖ ^ m * Real.exp (-1 * ‖x‖ ^ 2 / (4 * t))) <
        (1 + η / (8 * L)) * (L + η / 8) :=
      mul_lt_mul'' hb_lt hg1 hb_nonneg h0_le
    have hL_eta : L * (η / (8 * L)) = η / 8 := by field_simp
    have h8L : 8 ≤ 8 * L := by linarith
    have hquad : (η / (8 * L)) * (η / 8) ≤ η / 8 := by
      calc (η / (8 * L)) * (η / 8) ≤ 1 * (η / 8) :=
            mul_le_mul_of_nonneg_right
              ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = η / 8 := one_mul _
    nlinarith
  exact ⟨by linarith [(abs_lt.mp hae).1, (abs_lt.mp hce).1],
    by linarith [(abs_lt.mp hae).2, (abs_lt.mp hce).2]⟩

/-- Small-time asymptotic $A_d^{-1} c(t) (4\pi t)^{d/2} \to 1$ as $t \to 0^+$ for $d \ge 1$
(Section 2, lines 433–434). -/
theorem tendsto_inv_sphereArea_mul_heatKernelNormConst_mul (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun t : ℝ ↦ (sphereArea d)⁻¹ * heatKernelNormConst d t *
        (4 * Real.pi * t) ^ ((d : ℝ) / 2))
      (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ ↦ sphereArea d * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
      ∫ σ', heatKernelUnnorm d t (northPole d) σ' ∂rotorSphereMeasure (d + 1))
      (𝓝[>] 0) (𝓝 1) := by
    simpa [gaussMomentLimit_zero] using
      tendsto_sphereArea_mul_integral_norm_pow_heatKernelUnnorm d 0 hd (Or.inl rfl)
  have hinv := h0.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [heatKernelNormConst_of_pos d ht, neg_div, Real.rpow_neg (by positivity)]
  field_simp

/-- Small-time asymptotic $c(t) (4\pi t)^{d/2} \to A_d$ as $t \to 0^+$ for $d \ge 1$
(Section 2, lines 433–434). -/
theorem tendsto_heatKernelNormConst_mul (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun t : ℝ ↦ heatKernelNormConst d t * (4 * Real.pi * t) ^ ((d : ℝ) / 2))
      (𝓝[>] 0) (𝓝 (sphereArea d)) := by
  have h := (tendsto_inv_sphereArea_mul_heatKernelNormConst_mul d hd).const_mul (sphereArea d)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards with t
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (sphereArea_pos d).ne', one_mul]

end Papers.arxiv_2209_11850
end
