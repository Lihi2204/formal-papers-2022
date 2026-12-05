module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Pettie, Dingyu Wang, "Simpler and
   Better Cardinality Estimators for HyperLogLog and PCSA", arXiv:2208.10578,
   https://arxiv.org/abs/2208.10578. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10578.ScaleInvariance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance

/-!
# Independent Triangular-Array Delta Method for `τ`-GRA Estimators (`arXiv:2208.10578`)

This module develops the unified elementary delta-method engine `asymp_indep_array` for sample
means raised to the power `-τ⁻¹`, used to prove both Theorem 2 (`thm:asymp`) / Theorem 3
(`thm:ll`) in the i.i.d. setting and Theorem 4 (`thm:pcsa-tGRA`) for independent non-identically
distributed PCSA subsketches under standard Lean axioms.

## Main results

- `asymp_indep_array`: limiting expectation and normalized variance of
  `((1/m) ∑_{i=1}^m X_{m,i})^{-τ⁻¹}` under uniform `L²` tail control and a uniform negative
  moment `∃ α > 0, sup 𝔼[X_{m,i}^{-α}] < ∞`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2208_10578

/-! ### Elementary analytic and moment bounds -/

/-- Weighted AM-GM inequality: `2 * a * b ≤ η * a^2 + η⁻¹ * b^2` for any `η > 0`. -/
private lemma two_mul_le_weighted_sq {η a b : ℝ} (hη : 0 < η) :
    2 * a * b ≤ η * a ^ 2 + η⁻¹ * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt η * a - (Real.sqrt η)⁻¹ * b) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
  have h2 : (Real.sqrt η)⁻¹ ^ 2 = η⁻¹ := by rw [inv_pow, h1]
  have h3 : Real.sqrt η * (Real.sqrt η)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hη).ne'
  have hexp :
      (Real.sqrt η * a - (Real.sqrt η)⁻¹ * b) ^ 2 = η * a ^ 2 - 2 * a * b + η⁻¹ * b ^ 2 := by
    calc
      (Real.sqrt η * a - (Real.sqrt η)⁻¹ * b) ^ 2
          = Real.sqrt η ^ 2 * a ^ 2 - 2 * (Real.sqrt η * (Real.sqrt η)⁻¹) * (a * b) +
              (Real.sqrt η)⁻¹ ^ 2 * b ^ 2 := by ring
      _ = η * a ^ 2 - 2 * a * b + η⁻¹ * b ^ 2 := by rw [h1, h2, h3]; ring
  linarith

/-- Auxiliary lemma: `exp(-u) ≤ 1 - u + u^2 / 2` for all `u ≥ 0`. -/
private lemma exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t : ℝ, HasDerivAt g (t - 1 + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      have hd := (hasDerivAt_pow 2 t).div_const 2
      refine hd.congr_deriv ?_; ring
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      have hd := (hasDerivAt_id t).neg.exp
      refine hd.congr_deriv ?_; simp
    have htot := (h1.add h2).sub h3
    refine htot.congr_deriv ?_; ring
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hderiv t).deriv]
    linarith [Real.add_one_le_exp (-t)]
  have hge : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, hg0] at hge
  linarith

/-- Real power distributes over a finite product of nonnegative reals. -/
private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Product of finite independent integrable real random variables is integrable. -/
private lemma iIndepFun_integrable_finset_prod {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → Ω → ℝ}
    (hf_indep : iIndepFun f μ) (hf_meas : ∀ i, Measurable (f i))
    (hf_int : ∀ i, Integrable (f i) μ) (s : Finset ι) :
    Integrable (fun ω ↦ ∏ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hind : IndepFun (∏ j ∈ s, f j) (f a) μ :=
      hf_indep.indepFun_finsetProd_of_notMem hf_meas ha
    have ih' : Integrable (∏ j ∈ s, f j) μ :=
      ih.congr (Eventually.of_forall fun ω ↦ (Finset.prod_apply ω s f).symm)
    have hprod_eq : (fun ω ↦ ∏ i ∈ insert a s, f i ω) =
        fun ω ↦ (∏ j ∈ s, f j) ω * f a ω := by
      ext ω
      simp [Finset.prod_insert ha, mul_comm]
    rw [hprod_eq]
    exact (hind.symm.integrable_mul (hf_int a) ih').congr
      (Eventually.of_forall fun ω ↦ mul_comm _ _)

/-- Elementary Chernoff lower-tail bound for independent nonnegative `L²` random variables:
`P(Y_m ≤ μ_m / 2) ≤ exp(-m * μ_m² / (8 * C_sq))` whenever `s_m ≤ C_sq`. -/
private lemma chernoff_mean_le_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {X : Fin m → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) (hX_indep : iIndepFun X P)
    (hX_L2 : ∀ i, MemLp (X i) 2 P)
    {C_sq : ℝ} (hC_pos : 0 < C_sq)
    (hsq : (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (X i ω) ^ 2 ∂P ≤ C_sq) :
    let μ_m : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, X i ω ∂P
    0 < μ_m →
      P.real {ω | (m : ℝ)⁻¹ * ∑ i : Fin m, X i ω ≤ μ_m / 2} ≤
        Real.exp (-(m : ℝ) * μ_m ^ 2 / (8 * C_sq)) := by
  intro μ_m hμ_pos
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let t : ℝ := μ_m / (2 * C_sq)
  have ht : 0 < t := div_pos hμ_pos (by positivity)
  let Z : Fin m → Ω → ℝ := fun i ω ↦ Real.exp (-(t * X i ω))
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    Real.continuous_exp.measurable.comp ((measurable_const.mul (hX_meas i)).neg)
  have hZ_indep : iIndepFun Z P :=
    hX_indep.comp (fun _ x ↦ Real.exp (-(t * x)))
      (fun _ ↦ Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_id).neg))
  have hZ_int : ∀ i, Integrable (Z i) P := fun i ↦ by
    refine (integrable_const (1 : ℝ)).mono' (hZ_meas i).aestronglyMeasurable ?_
    filter_upwards [hX_nn i] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hω))
  have hZ_bound : ∀ i, ∫ ω, Z i ω ∂P ≤
      Real.exp (-(t * ∫ ω, X i ω ∂P) + t ^ 2 / 2 * ∫ ω, (X i ω) ^ 2 ∂P) := by
    intro i
    have hX1 : Integrable (X i) P := (hX_L2 i).integrable one_le_two
    have hX2 : Integrable (fun ω ↦ (X i ω) ^ 2) P := (hX_L2 i).integrable_sq
    have hlin : Integrable (fun ω ↦ 1 - t * X i ω) P :=
      (integrable_const (1 : ℝ)).sub (hX1.const_mul t)
    have hquad : Integrable (fun ω ↦ t ^ 2 / 2 * (X i ω) ^ 2) P := hX2.const_mul (t ^ 2 / 2)
    have hdom : Integrable (fun ω ↦ (1 - t * X i ω) + t ^ 2 / 2 * (X i ω) ^ 2) P :=
      hlin.add hquad
    have hle : ∫ ω, Z i ω ∂P ≤ ∫ ω, ((1 - t * X i ω) + t ^ 2 / 2 * (X i ω) ^ 2) ∂P := by
      refine integral_mono_ae (hZ_int i) hdom ?_
      filter_upwards [hX_nn i] with ω hω
      have h1 := exp_neg_le_one_sub_add_sq_div_two (mul_nonneg ht.le hω)
      calc
        Z i ω ≤ 1 - t * X i ω + (t * X i ω) ^ 2 / 2 := h1
        _ = (1 - t * X i ω) + t ^ 2 / 2 * (X i ω) ^ 2 := by ring
    have hcalc : ∫ ω, ((1 - t * X i ω) + t ^ 2 / 2 * (X i ω) ^ 2) ∂P =
        1 + (-(t * ∫ ω, X i ω ∂P) + t ^ 2 / 2 * ∫ ω, (X i ω) ^ 2 ∂P) := by
      rw [integral_add hlin hquad, integral_sub (integrable_const 1) (hX1.const_mul t),
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
      ring
    rw [hcalc] at hle
    have hexp :=
      Real.add_one_le_exp (-(t * ∫ ω, X i ω ∂P) + t ^ 2 / 2 * ∫ ω, (X i ω) ^ 2 ∂P)
    linarith
  have hprod_int : Integrable (fun ω ↦ ∏ i : Fin m, Z i ω) P :=
    iIndepFun_integrable_finset_prod hZ_indep hZ_meas hZ_int Finset.univ
  have hprod_eq : (fun ω ↦ Real.exp (-(t * ∑ i : Fin m, X i ω))) = fun ω ↦ ∏ i : Fin m, Z i ω := by
    ext ω
    simp only [Z, ← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  have hmgf : ∫ ω, Real.exp (-(t * ∑ i : Fin m, X i ω)) ∂P ≤
      Real.exp ((m : ℝ) * (-(t * μ_m) + t ^ 2 / 2 * C_sq)) := by
    rw [hprod_eq, hZ_indep.integral_fun_prod_eq_prod_integral
      (fun i ↦ (hZ_meas i).aestronglyMeasurable)]
    calc
      ∏ i : Fin m, ∫ ω, Z i ω ∂P
          ≤ ∏ i : Fin m, Real.exp (-(t * ∫ ω, X i ω ∂P) + t ^ 2 / 2 * ∫ ω, (X i ω) ^ 2 ∂P) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun ω ↦ (Real.exp_pos _).le)
              fun i _ ↦ hZ_bound i
      _ = Real.exp (∑ i : Fin m, (-(t * ∫ ω, X i ω ∂P) + t ^ 2 / 2 * ∫ ω, (X i ω) ^ 2 ∂P)) := by
            rw [Real.exp_sum]
      _ ≤ Real.exp ((m : ℝ) * (-(t * μ_m) + t ^ 2 / 2 * C_sq)) := by
            refine Real.exp_le_exp.mpr ?_
            rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have hsum_mu : ∑ i : Fin m, ∫ ω, X i ω ∂P = (m : ℝ) * μ_m := by
              simp only [μ_m]; field_simp [hmR.ne']
            have hsum_sq : ∑ i : Fin m, ∫ ω, (X i ω) ^ 2 ∂P ≤ (m : ℝ) * C_sq := by
              have := mul_le_mul_of_nonneg_left hsq hmR.le
              rwa [mul_inv_cancel_left₀ hmR.ne'] at this
            rw [hsum_mu]
            nlinarith [sq_nonneg t]
  let A : Set Ω := {ω | (m : ℝ)⁻¹ * ∑ i : Fin m, X i ω ≤ μ_m / 2}
  have hmarkov : Real.exp (-(t * (m : ℝ) * μ_m / 2)) * P.real A ≤
      ∫ ω, Real.exp (-(t * ∑ i : Fin m, X i ω)) ∂P := by
    have hsub : A ⊆ {ω | Real.exp (-(t * (m : ℝ) * μ_m / 2)) ≤
        Real.exp (-(t * ∑ i : Fin m, X i ω))} := by
      intro ω hω
      dsimp only [A] at hω ⊢
      refine Real.exp_le_exp.mpr ?_
      have h1 : ∑ i : Fin m, X i ω ≤ (m : ℝ) * (μ_m / 2) := by
        have := mul_le_mul_of_nonneg_left hω hmR.le
        rwa [mul_inv_cancel_left₀ hmR.ne'] at this
      nlinarith
    calc
      Real.exp (-(t * (m : ℝ) * μ_m / 2)) * P.real A
          ≤ Real.exp (-(t * (m : ℝ) * μ_m / 2)) *
              P.real {ω | Real.exp (-(t * (m : ℝ) * μ_m / 2)) ≤
                Real.exp (-(t * ∑ i : Fin m, X i ω))} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
      _ ≤ ∫ ω, Real.exp (-(t * ∑ i : Fin m, X i ω)) ∂P := by
            refine mul_meas_ge_le_integral_of_nonneg
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (by rwa [hprod_eq]) _
  have hfinal := hmarkov.trans hmgf
  have hexp_pos : 0 < Real.exp (-(t * (m : ℝ) * μ_m / 2)) := Real.exp_pos _
  have hdiv : P.real A ≤
      Real.exp ((m : ℝ) * (-(t * μ_m) + t ^ 2 / 2 * C_sq)) /
        Real.exp (-(t * (m : ℝ) * μ_m / 2)) :=
    (le_div_iff₀' hexp_pos).mpr hfinal
  rw [← Real.exp_sub] at hdiv
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have heq : (m : ℝ) * (-(t * μ_m) + t ^ 2 / 2 * C_sq) - -(t * (m : ℝ) * μ_m / 2) =
      -(m : ℝ) * μ_m ^ 2 / (8 * C_sq) := by
    simp only [t]
    field_simp [hC_pos.ne']
    ring
  rw [heq]

/-- AM-GM + Young negative-moment bound: if independent `X i > 0` a.s. have uniform `(-α)`-moments
bounded by `C_neg`, then for every `p > 0` and every `m ≥ p / α`, `((1/m) ∑ X_i)^(-p)` is
integrable with integral bounded by `(max C_neg 1) ^ (p / α)`. -/
private lemma integral_mean_rpow_neg_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {X : Fin m → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_pos : ∀ i, ∀ᵐ ω ∂P, 0 < X i ω) (hX_indep : iIndepFun X P)
    {α p C_neg : ℝ} (hα : 0 < α) (hp : 0 < p) (hm_ge : p / α ≤ m)
    (hneg : ∀ i, Integrable (fun ω ↦ (X i ω) ^ (-α)) P ∧ ∫ ω, (X i ω) ^ (-α) ∂P ≤ C_neg) :
    let Y : Ω → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, X i ω
    Integrable (fun ω ↦ (Y ω) ^ (-p)) P ∧
      ∫ ω, (Y ω) ^ (-p) ∂P ≤ (max C_neg 1) ^ (p / α) := by
  intro Y
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let c : ℝ := max C_neg 1
  have hc_pos : 0 < c := lt_of_lt_of_le one_pos (le_max_right C_neg 1)
  let q : ℝ := p / ((m : ℝ) * α)
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ 1 := by
    rw [div_le_one (mul_pos hmR hα)]
    have := (div_le_iff₀ hα).mp hm_ge
    linarith
  let Z : Fin m → Ω → ℝ := fun i ω ↦ (X i ω) ^ (-(p / m))
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ (hX_meas i).pow_const (-(p / m))
  have hZ_indep : iIndepFun Z P :=
    hX_indep.comp (fun _ x ↦ x ^ (-(p / m))) (fun _ ↦ measurable_id.pow_const (-(p / m)))
  have hZ_bound : ∀ i, Integrable (Z i) P ∧ ∫ ω, Z i ω ∂P ≤ c ^ q := by
    intro i
    have hdom_int : Integrable (fun ω ↦ c ^ q * (q * ((X i ω) ^ (-α) / c) + (1 - q))) P :=
      (((hneg i).1.div_const c).const_mul q |>.add (integrable_const (1 - q))).const_mul (c ^ q)
    have hle_ae : ∀ᵐ ω ∂P, Z i ω ≤ c ^ q * (q * ((X i ω) ^ (-α) / c) + (1 - q)) := by
      filter_upwards [hX_pos i] with ω hω
      have hu_nn : 0 ≤ (X i ω) ^ (-α) / c := div_nonneg (Real.rpow_pos_of_pos hω _).le hc_pos.le
      have hyoung := Real.geom_mean_le_arith_mean2_weighted hq_pos.le (sub_nonneg.mpr hq_le)
        hu_nn zero_le_one (add_sub_cancel q 1)
      rw [Real.one_rpow, mul_one, mul_one] at hyoung
      have hpow : Z i ω = c ^ q * ((X i ω) ^ (-α) / c) ^ q := by
        rw [Real.div_rpow (Real.rpow_pos_of_pos hω _).le hc_pos.le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc_pos q).ne',
          ← Real.rpow_mul hω.le]
        simp only [Z, q]
        congr 1; field_simp [hmR.ne', hα.ne']
      rw [hpow]
      exact mul_le_mul_of_nonneg_left hyoung (Real.rpow_pos_of_pos hc_pos q).le
    have hZ_int : Integrable (Z i) P := by
      refine hdom_int.mono' (hZ_meas i).aestronglyMeasurable ?_
      filter_upwards [hX_pos i, hle_ae] with ω hω hle
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hω _).le]
      exact hle
    refine ⟨hZ_int, ?_⟩
    have hint_le : ∫ ω, Z i ω ∂P ≤ ∫ ω, c ^ q * (q * ((X i ω) ^ (-α) / c) + (1 - q)) ∂P :=
      integral_mono_ae hZ_int hdom_int hle_ae
    have hcalc : ∫ ω, c ^ q * (q * ((X i ω) ^ (-α) / c) + (1 - q)) ∂P =
        c ^ q * (q * ((∫ ω, (X i ω) ^ (-α) ∂P) / c) + (1 - q)) := by
      rw [integral_const_mul, integral_add (((hneg i).1.div_const c).const_mul q)
        (integrable_const (1 - q)), integral_const_mul, integral_div, integral_const,
        probReal_univ, one_smul]
    rw [hcalc] at hint_le
    have hdiv_le : (∫ ω, (X i ω) ^ (-α) ∂P) / c ≤ 1 :=
      (div_le_one hc_pos).mpr ((hneg i).2.trans (le_max_left C_neg 1))
    have hinner : q * ((∫ ω, (X i ω) ^ (-α) ∂P) / c) + (1 - q) ≤ 1 := by nlinarith
    calc
      ∫ ω, Z i ω ∂P ≤ c ^ q * 1 :=
        hint_le.trans (mul_le_mul_of_nonneg_left hinner (Real.rpow_pos_of_pos hc_pos q).le)
      _ = c ^ q := mul_one _
  have hprod_int : Integrable (fun ω ↦ ∏ i : Fin m, Z i ω) P :=
    iIndepFun_integrable_finset_prod hZ_indep hZ_meas (fun i ↦ (hZ_bound i).1) Finset.univ
  have hY_meas : Measurable (fun ω ↦ (Y ω) ^ (-p)) :=
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i)).pow_const (-p)
  have hpos_all : ∀ᵐ ω ∂P, ∀ i : Fin m, 0 < X i ω := ae_all_iff.mpr hX_pos
  have hY_le_prod : ∀ᵐ ω ∂P, (Y ω) ^ (-p) ≤ ∏ i : Fin m, Z i ω := by
    filter_upwards [hpos_all] with ω hω
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin m ↦ (m : ℝ)⁻¹)
      (fun i ↦ X i ω) (fun _ _ ↦ inv_nonneg.mpr hmR.le)
      (by simp [hmR.ne']) (fun i _ ↦ (hω i).le)
    rw [← Finset.mul_sum] at hamgm
    have hGpos : 0 < ∏ i : Fin m, (X i ω) ^ (m : ℝ)⁻¹ :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hω i) _
    have hYpos : 0 < Y ω := lt_of_lt_of_le hGpos hamgm
    have hrpow_anti : (Y ω) ^ (-p) ≤ (∏ i : Fin m, (X i ω) ^ (m : ℝ)⁻¹) ^ (-p) := by
      rw [Real.rpow_neg hYpos.le, Real.rpow_neg hGpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hGpos p)
        (Real.rpow_le_rpow hGpos.le hamgm hp.le)
    have hprod_pow : (∏ i : Fin m, (X i ω) ^ (m : ℝ)⁻¹) ^ (-p) = ∏ i : Fin m, Z i ω := by
      rw [finset_prod_rpow _ _ _ (fun i _ ↦ (Real.rpow_pos_of_pos (hω i) _).le)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (hω i).le]
      simp only [Z, div_eq_mul_inv]; congr 1; ring
    rwa [hprod_pow] at hrpow_anti
  have hY_int : Integrable (fun ω ↦ (Y ω) ^ (-p)) P := by
    refine hprod_int.mono' hY_meas.aestronglyMeasurable ?_
    filter_upwards [hpos_all, hY_le_prod] with ω hω hle
    have hYpos : 0 < Y ω := mul_pos (inv_pos.mpr hmR)
      (Finset.sum_pos (fun i _ ↦ hω i)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)))
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hYpos _).le]
    exact hle
  have hZ_int_nn : ∀ i : Fin m, 0 ≤ ∫ ω, Z i ω ∂P := fun i ↦
    integral_nonneg_of_ae (f := Z i) (by
      filter_upwards [hX_pos i] with ω hω
      exact (Real.rpow_pos_of_pos hω _).le)
  refine ⟨hY_int, ?_⟩
  calc
    ∫ ω, (Y ω) ^ (-p) ∂P ≤ ∫ ω, ∏ i : Fin m, Z i ω ∂P :=
      integral_mono_ae hY_int hprod_int hY_le_prod
    _ = ∏ i : Fin m, ∫ ω, Z i ω ∂P :=
      hZ_indep.integral_fun_prod_eq_prod_integral (fun i ↦ (hZ_meas i).aestronglyMeasurable)
    _ ≤ ∏ _i : Fin m, c ^ q :=
      Finset.prod_le_prod₀ (fun i _ ↦ hZ_int_nn i) (fun i _ ↦ (hZ_bound i).2)
    _ = (c ^ q) ^ m := by simp
    _ = c ^ (p / α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]
      congr 1; simp only [q]; field_simp [hmR.ne', hα.ne']

/-- Fourth-moment bound for a sum of `m` independent mean-zero bounded random variables:
`∫ (∑ U_i)^4 ≤ 3 * m^2 * B^4`. -/
private lemma integral_sum_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {U : Fin m → Ω → ℝ} (hU_meas : ∀ i, Measurable (U i))
    (hU_indep : iIndepFun U P) (hU_mean : ∀ i, ∫ ω, U i ω ∂P = 0)
    {B : ℝ} (hB : 0 ≤ B) (hU_bdd : ∀ i ω, |U i ω| ≤ B) :
    ∫ ω, (∑ i : Fin m, U i ω) ^ 4 ∂P ≤ 3 * (m : ℝ) ^ 2 * B ^ 4 := by
  classical
  have hterm_bdd : ∀ i j k l ω, |U i ω * U j ω * U k ω * U l ω| ≤ B ^ 4 := fun i j k l ω ↦ by
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := mul_le_mul (hU_bdd i ω) (hU_bdd j ω) (abs_nonneg _) hB
    have h2 := mul_le_mul h1 (hU_bdd k ω) (abs_nonneg _) (mul_nonneg hB hB)
    have h3 := mul_le_mul h2 (hU_bdd l ω) (abs_nonneg _) (by positivity)
    linarith [show B * B * B * B = B ^ 4 by ring]
  have hterm_int : ∀ i j k l, Integrable (fun ω ↦ U i ω * U j ω * U k ω * U l ω) P :=
    fun i j k l ↦ (integrable_const (B ^ 4)).mono'
      ((((hU_meas i).mul (hU_meas j)).mul (hU_meas k)).mul (hU_meas l)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hterm_bdd i j k l ω)
  have hexpand : ∀ ω, (∑ i : Fin m, U i ω) ^ 4 =
      ∑ t : Fin m × Fin m × Fin m × Fin m, U t.1 ω * U t.2.1 ω * U t.2.2.1 ω * U t.2.2.2 ω := by
    intro ω
    rw [pow_succ', pow_succ', pow_succ', pow_one]
    simp only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type, mul_assoc]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun t _ ↦ hterm_int t.1 t.2.1 t.2.2.1 t.2.2.2]
  have hzero_of_disj : ∀ (a b c d : Fin m), a ≠ b → a ≠ c → a ≠ d →
      ∫ ω, U a ω * (U b ω * U c ω * U d ω) ∂P = 0 := by
    intro a b c d hab hac had
    let S : Finset (Fin m) := {a}
    let T : Finset (Fin m) := {b, c, d}
    have hST : Disjoint S T := by simp [S, T, hab, hac, had]
    have hind_ST := hU_indep.indepFun_finset S T hST hU_meas
    let φ : (S → ℝ) → ℝ := fun f ↦ f ⟨a, by simp [S]⟩
    let ψ : (T → ℝ) → ℝ := fun f ↦
      f ⟨b, by simp [T]⟩ * f ⟨c, by simp [T]⟩ * f ⟨d, by simp [T]⟩
    have hφ_m : Measurable φ := measurable_pi_apply _
    have hψ_m : Measurable ψ := by unfold ψ; fun_prop
    have hind := hind_ST.comp hφ_m hψ_m
    have heq : (fun ω ↦ U a ω * (U b ω * U c ω * U d ω)) =
        (φ ∘ fun ω (i : S) ↦ U i ω) * (ψ ∘ fun ω (i : T) ↦ U i ω) := rfl
    rw [heq, hind.integral_mul_eq_mul_integral
      (hU_meas a).aestronglyMeasurable
      (((hU_meas b).mul (hU_meas c)).mul (hU_meas d)).aestronglyMeasurable]
    change (∫ ω, U a ω ∂P) * _ = 0
    rw [hU_mean a, zero_mul]
  let P_good : Fin m × Fin m × Fin m × Fin m → Prop :=
    fun t ↦ (t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2) ∨
            (t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2) ∨
            (t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1)
  have hzero_bad : ∀ t : Fin m × Fin m × Fin m × Fin m, ¬ P_good t →
      ∫ ω, U t.1 ω * U t.2.1 ω * U t.2.2.1 ω * U t.2.2.2 ω ∂P = 0 := by
    intro ⟨i, j, k, l⟩ hbad
    simp only [P_good, not_or, not_and] at hbad
    by_cases h1 : i ≠ j ∧ i ≠ k ∧ i ≠ l
    · simpa [mul_assoc] using hzero_of_disj i j k l h1.1 h1.2.1 h1.2.2
    · by_cases h2 : j ≠ i ∧ j ≠ k ∧ j ≠ l
      · have := hzero_of_disj j i k l h2.1 h2.2.1 h2.2.2
        convert this using 2; ext ω; ring
      · by_cases h3 : k ≠ i ∧ k ≠ j ∧ k ≠ l
        · have := hzero_of_disj k i j l h3.1 h3.2.1 h3.2.2
          convert this using 2; ext ω; ring
        · by_cases h4 : l ≠ i ∧ l ≠ j ∧ l ≠ k
          · have := hzero_of_disj l i j k h4.1 h4.2.1 h4.2.2
            convert this using 2; ext ω; ring
          · exfalso
            rcases eq_or_ne i j with rfl | hij
            · rcases eq_or_ne k l with rfl | hkl
              · exact hbad.1 rfl rfl
              · rcases eq_or_ne k i with rfl | hki
                · exact h4 ⟨Ne.symm hkl, Ne.symm hkl, Ne.symm hkl⟩
                · exact h3 ⟨hki, hki, hkl⟩
            · rcases eq_or_ne i k with rfl | hik
              · rcases eq_or_ne j l with rfl | hjl
                · exact hbad.2.1 rfl rfl
                · rcases eq_or_ne j i with rfl | hji
                  · exact hij rfl
                  · exact h2 ⟨hji, hji, hjl⟩
              · rcases eq_or_ne i l with rfl | hil
                · rcases eq_or_ne j k with rfl | hjk
                  · exact hbad.2.2 rfl rfl
                  · exact h2 ⟨Ne.symm hij, hjk, Ne.symm hij⟩
                · exact h1 ⟨hij, hik, hil⟩
  let S_good : Finset (Fin m × Fin m × Fin m × Fin m) := Finset.univ.filter P_good
  have hsum_good :
      ∑ t : Fin m × Fin m × Fin m × Fin m,
        ∫ ω, U t.1 ω * U t.2.1 ω * U t.2.2.1 ω * U t.2.2.2 ω ∂P =
      ∑ t ∈ S_good, ∫ ω, U t.1 ω * U t.2.1 ω * U t.2.2.1 ω * U t.2.2.2 ω ∂P := by
    rw [← Finset.sum_subset (Finset.filter_subset P_good Finset.univ)]
    intro t _ ht
    exact hzero_bad t (by simpa [S_good] using ht)
  rw [hsum_good]
  have hcard : S_good.card ≤ 3 * m ^ 2 := by
    let A1 := (Finset.univ : Finset (Fin m × Fin m)).image fun p ↦ (p.1, p.1, p.2, p.2)
    let A2 := (Finset.univ : Finset (Fin m × Fin m)).image fun p ↦ (p.1, p.2, p.1, p.2)
    let A3 := (Finset.univ : Finset (Fin m × Fin m)).image fun p ↦ (p.1, p.2, p.2, p.1)
    have hsub : S_good ⊆ A1 ∪ A2 ∪ A3 := by
      intro ⟨i, j, k, l⟩ ht
      simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and, P_good] at ht
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, A1, A2, A3]
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Or.inl ⟨(i, k), rfl⟩)
      · exact Or.inl (Or.inr ⟨(i, j), rfl⟩)
      · exact Or.inr ⟨(i, j), rfl⟩
    have hc1 : A1.card ≤ m ^ 2 := Finset.card_image_le.trans (by simp [sq])
    have hc2 : A2.card ≤ m ^ 2 := Finset.card_image_le.trans (by simp [sq])
    have hc3 : A3.card ≤ m ^ 2 := Finset.card_image_le.trans (by simp [sq])
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le A1 A2
    omega
  have hterm_le : ∀ t ∈ S_good,
      ∫ ω, U t.1 ω * U t.2.1 ω * U t.2.2.1 ω * U t.2.2.2 ω ∂P ≤ B ^ 4 := fun t _ ↦ by
    have h := integral_mono (hterm_int t.1 t.2.1 t.2.2.1 t.2.2.2) (integrable_const (B ^ 4))
      fun ω ↦ (le_abs_self _).trans (hterm_bdd t.1 t.2.1 t.2.2.1 t.2.2.2 ω)
    simpa using h
  calc
    ∑ t ∈ S_good, ∫ ω, U t.1 ω * U t.2.1 ω * U t.2.2.1 ω * U t.2.2.2 ω ∂P
        ≤ ∑ _t ∈ S_good, B ^ 4 := Finset.sum_le_sum hterm_le
    _ = (S_good.card : ℝ) * B ^ 4 := by simp
    _ ≤ (3 * (m : ℝ) ^ 2) * B ^ 4 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Variance of a finite sum of independent `L²` random variables equals the sum of variances. -/
private lemma variance_sum_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hX_L2 : ∀ i, MemLp (X i) 2 P) :
    variance (fun ω ↦ ∑ i : ι, X i ω) P = ∑ i : ι, variance (X i) P := by
  classical
  rw [variance_fun_sum hX_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · exact covariance_self (hX_L2 i).aestronglyMeasurable.aemeasurable
  · intro j _ hji
    exact (hX_indep.indepFun hji.symm).covariance_eq_zero (hX_L2 i) (hX_L2 j)
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Truncation lemma: under uniform `L²` tail control (`hUI`) and bounded average variance,
`m * ∫_{|Y_m - μ_m| > δ} (Y_m - μ_m)² → 0` as `m → ∞`. -/
private lemma tendsto_mul_setIntegral_sq_large_dev
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {X : ∀ m, Fin m → Ω m → ℝ}
    (hX_meas : ∀ m i, Measurable (X m i))
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_L2 : ∀ m i, MemLp (X m i) 2 (P m))
    {V_max : ℝ}
    (hvar_bdd : ∀ m : ℕ, 0 < m → (m : ℝ)⁻¹ * ∑ i : Fin m, variance (X m i) (P m) ≤ V_max)
    (hUI : ∀ ε > 0, ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω in {ω | M < |X m i ω - ∫ ω', X m i ω' ∂(P m)|},
          (X m i ω - ∫ ω', X m i ω' ∂(P m)) ^ 2 ∂(P m) ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m : ℕ ↦
      let μ_m := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, X m i ω ∂(P m)
      let Y := fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, X m i ω
      (m : ℝ) * ∫ ω in {ω | δ < |Y ω - μ_m|}, (Y ω - μ_m) ^ 2 ∂(P m))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM_pos, hM⟩ := hUI (ε / 4) (by positivity)
  let B : ℝ := 2 * M
  have hB_pos : 0 < B := by positivity
  let η : ℝ := ε / (12 * B ^ 4)
  have hη_pos : 0 < η := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * η⁻¹ * V_max / (ε * δ ^ 2))
  refine ⟨max N0 1, fun m hm_ge ↦ ?_⟩
  have hm : 0 < m := lt_of_lt_of_le one_pos ((le_max_right N0 1).trans hm_ge)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_gt : 4 * η⁻¹ * V_max / (ε * δ ^ 2) < m :=
    lt_of_lt_of_le hN0 (by exact_mod_cast (le_max_left N0 1).trans hm_ge)
  set μ_m : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, X m i ω ∂(P m)
  set Y : Ω m → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, X m i ω
  set E : Set (Ω m) := {ω | δ < |Y ω - μ_m|}
  have hY_meas : Measurable Y :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas m i)
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const ((hY_meas.sub measurable_const).norm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg hmR.le (setIntegral_nonneg hE_meas fun ω _ ↦ sq_nonneg _))]
  let W : Fin m → Ω m → ℝ := fun i ω ↦ X m i ω - ∫ ω', X m i ω' ∂(P m)
  let U0 : Fin m → Ω m → ℝ := fun i ω ↦ if |W i ω| ≤ M then W i ω else 0
  let V0 : Fin m → Ω m → ℝ := fun i ω ↦ if M < |W i ω| then W i ω else 0
  let U : Fin m → Ω m → ℝ := fun i ω ↦ U0 i ω - ∫ ω', U0 i ω' ∂(P m)
  let V : Fin m → Ω m → ℝ := fun i ω ↦ V0 i ω - ∫ ω', V0 i ω' ∂(P m)
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦ (hX_meas m i).sub measurable_const
  have hU0_meas : ∀ i, Measurable (U0 i) := fun i ↦
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (hW_meas i)) measurable_const)
      (hW_meas i) measurable_const
  have hV0_meas : ∀ i, Measurable (V0 i) := fun i ↦
    Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hW_meas i)))
      (hW_meas i) measurable_const
  have hU_meas : ∀ i, Measurable (U i) := fun i ↦ (hU0_meas i).sub measurable_const
  have hV_meas : ∀ i, Measurable (V i) := fun i ↦ (hV0_meas i).sub measurable_const
  have hW_L2 : ∀ i, MemLp (W i) 2 (P m) := fun i ↦ (hX_L2 m i).sub (memLp_const _)
  have hU0_bdd : ∀ i ω, |U0 i ω| ≤ M := fun i ω ↦ by
    simp only [U0]; split_ifs with h
    · exact h
    · simp [hM_pos.le]
  have hU0_int : ∀ i, Integrable (U0 i) (P m) := fun i ↦
    (integrable_const M).mono' (hU0_meas i).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hU0_bdd i ω)
  have hU_bdd : ∀ i ω, |U i ω| ≤ B := fun i ω ↦ by
    have hmean : |∫ ω', U0 i ω' ∂(P m)| ≤ M := by
      calc
        |∫ ω', U0 i ω' ∂(P m)| ≤ ∫ ω', |U0 i ω'| ∂(P m) := abs_integral_le_integral_abs
        _ ≤ ∫ _ω', M ∂(P m) := integral_mono (hU0_int i).abs (integrable_const M) (hU0_bdd i)
        _ = M := by simp
    have h1 := abs_sub (U0 i ω) (∫ ω', U0 i ω' ∂(P m))
    linarith [hU0_bdd i ω, hmean]
  have hU_L2 : ∀ i, MemLp (U i) 2 (P m) := fun i ↦
    MemLp.of_bound (hU_meas i).aestronglyMeasurable B
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hU_bdd i ω)
  have hU_mean : ∀ i, ∫ ω, U i ω ∂(P m) = 0 := fun i ↦ by
    simp only [U]
    rw [integral_sub (hU0_int i) (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hV0_L2 : ∀ i, MemLp (V0 i) 2 (P m) := fun i ↦ by
    refine (hW_L2 i).mono (hV0_meas i).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    simp only [V0, Real.norm_eq_abs]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have hV_L2 : ∀ i, MemLp (V i) 2 (P m) := fun i ↦ (hV0_L2 i).sub (memLp_const _)
  have hV_mean : ∀ i, ∫ ω, V i ω ∂(P m) = 0 := fun i ↦ by
    simp only [V]
    rw [integral_sub ((hV0_L2 i).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hW_mean : ∀ i, ∫ ω, W i ω ∂(P m) = 0 := fun i ↦ by
    simp only [W]
    rw [integral_sub ((hX_L2 m i).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hUV_eq : ∀ i ω, U i ω + V i ω = W i ω := fun i ω ↦ by
    have hsum0 : ∀ ω', U0 i ω' + V0 i ω' = W i ω' := fun ω' ↦ by
      simp only [U0, V0]
      by_cases h : |W i ω'| ≤ M
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    have hint_sum : (∫ ω', U0 i ω' ∂(P m)) + ∫ ω', V0 i ω' ∂(P m) = 0 := by
      rw [← integral_add (hU0_int i) ((hV0_L2 i).integrable one_le_two)]
      simpa [hsum0] using hW_mean i
    simp only [U, V]
    linarith [hsum0 ω]
  have hU_indep : iIndepFun U (P m) := by
    refine (hX_indep m).comp
      (fun i x ↦ (if |x - ∫ ω', X m i ω' ∂(P m)| ≤ M then x - ∫ ω', X m i ω' ∂(P m) else 0) -
        ∫ ω', U0 i ω' ∂(P m)) fun i ↦ ?_
    have hm1 : Measurable (· - ∫ ω', X m i ω' ∂(P m)) := measurable_id.sub measurable_const
    exact (Measurable.ite (measurableSet_le hm1.norm measurable_const) hm1 measurable_const).sub
      measurable_const
  have hV_indep : iIndepFun V (P m) := by
    refine (hX_indep m).comp
      (fun i x ↦ (if M < |x - ∫ ω', X m i ω' ∂(P m)| then x - ∫ ω', X m i ω' ∂(P m) else 0) -
        ∫ ω', V0 i ω' ∂(P m)) fun i ↦ ?_
    have hm1 : Measurable (· - ∫ ω', X m i ω' ∂(P m)) := measurable_id.sub measurable_const
    exact (Measurable.ite (measurableSet_lt measurable_const hm1.norm) hm1 measurable_const).sub
      measurable_const
  let Ubar : Ω m → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, U i ω
  let Vbar : Ω m → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, V i ω
  have hY_split : ∀ ω, Y ω - μ_m = Ubar ω + Vbar ω := fun ω ↦ by
    simp only [Y, μ_m, Ubar, Vbar, ← mul_add, ← Finset.sum_add_distrib, hUV_eq, W,
      Finset.sum_sub_distrib]
    ring
  have hUbar_L2 : MemLp Ubar 2 (P m) :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hU_L2 i).const_mul (m : ℝ)⁻¹
  have hVbar_L2 : MemLp Vbar 2 (P m) :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hV_L2 i).const_mul (m : ℝ)⁻¹
  have hUbar_bdd : ∀ ω, |Ubar ω| ≤ B := fun ω ↦ by
    calc
      |Ubar ω| = (m : ℝ)⁻¹ * |∑ i : Fin m, U i ω| := by
        simp only [Ubar, abs_mul, abs_of_pos (inv_pos.mpr hmR)]
      _ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, |U i ω| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hmR.le)
      _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hU_bdd i ω) (inv_nonneg.mpr hmR.le)
      _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hmR.ne']
  have hUbar4_int : Integrable (fun ω ↦ (Ubar ω) ^ 4) (P m) :=
    (integrable_const (B ^ 4)).mono'
      (hUbar_L2.aestronglyMeasurable.pow 4)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hUbar_bdd ω) 4
        rwa [Even.pow_abs (by decide : Even 4)] at h1)
  have hVbar_sq : (m : ℝ) * ∫ ω, (Vbar ω) ^ 2 ∂(P m) ≤ ε / 4 := by
    have hVbar_mean : ∫ ω, Vbar ω ∂(P m) = 0 := by
      simp only [Vbar]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hV_L2 i).integrable one_le_two]
      simp [hV_mean]
    have hvar_V : ∫ ω, (Vbar ω) ^ 2 ∂(P m) = variance Vbar (P m) :=
      (variance_of_integral_eq_zero hVbar_L2.aestronglyMeasurable.aemeasurable hVbar_mean).symm
    rw [hvar_V]
    have hvar_Vbar : variance Vbar (P m) = (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, variance (V i) (P m) := by
      simp only [Vbar]
      rw [variance_const_mul, variance_sum_of_iIndepFun hV_indep hV_L2]
    rw [hvar_Vbar]
    have hVi_le : ∀ i : Fin m, variance (V i) (P m) ≤
        ∫ ω in {ω | M < |W i ω|}, (W i ω) ^ 2 ∂(P m) := by
      intro i
      rw [variance_eq_sub (hV_L2 i), hV_mean i, zero_pow two_ne_zero, sub_zero]
      change ∫ ω, (V i ω) ^ 2 ∂(P m) ≤ _
      have hV_eq_var : ∫ ω, (V i ω) ^ 2 ∂(P m) = variance (V0 i) (P m) :=
        (variance_eq_integral (hV0_meas i).aemeasurable).symm
      rw [hV_eq_var, variance_eq_sub (hV0_L2 i)]
      have hsq_nonneg : 0 ≤ (∫ ω, V0 i ω ∂(P m)) ^ 2 := sq_nonneg _
      have hset : ∫ ω, (V0 i ω) ^ 2 ∂(P m) = ∫ ω in {ω | M < |W i ω|}, (W i ω) ^ 2 ∂(P m) := by
        have hmeas_set : MeasurableSet {ω | M < |W i ω|} :=
          measurableSet_lt measurable_const (continuous_abs.measurable.comp (hW_meas i))
        rw [← integral_indicator hmeas_set]
        congr 1; ext ω
        simp only [V0, Set.indicator, mem_ofPred_eq]
        split_ifs <;> simp
      change (∫ ω, (V0 i ω) ^ 2 ∂(P m)) - (∫ ω, V0 i ω ∂(P m)) ^ 2 ≤ _
      linarith
    calc
      (m : ℝ) * ((m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, variance (V i) (P m))
          = (m : ℝ)⁻¹ * ∑ i : Fin m, variance (V i) (P m) := by field_simp [hmR.ne']
      _ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω in {ω | M < |W i ω|}, (W i ω) ^ 2 ∂(P m) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hVi_le i) (inv_nonneg.mpr hmR.le)
      _ ≤ ε / 4 := hM m hm
  have hUbar4_bound : (m : ℝ) ^ 2 * ∫ ω, (Ubar ω) ^ 4 ∂(P m) ≤ 3 * B ^ 4 := by
    have heq : (fun ω ↦ (Ubar ω) ^ 4) = fun ω ↦ (m : ℝ)⁻¹ ^ 4 * (∑ i : Fin m, U i ω) ^ 4 := by
      ext ω; simp only [Ubar, mul_pow]
    rw [heq, integral_const_mul]
    have h4 := integral_sum_pow_four_le hU_meas hU_indep hU_mean hB_pos.le hU_bdd
    calc
      (m : ℝ) ^ 2 * ((m : ℝ)⁻¹ ^ 4 * ∫ ω, (∑ i : Fin m, U i ω) ^ 4 ∂(P m))
          ≤ (m : ℝ) ^ 2 * ((m : ℝ)⁻¹ ^ 4 * (3 * (m : ℝ) ^ 2 * B ^ 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
      _ = 3 * B ^ 4 := by field_simp [hmR.ne']
  have hCheb : (P m).real E ≤ V_max / ((m : ℝ) * δ ^ 2) := by
    have hY_L2 : MemLp Y 2 (P m) :=
      (memLp_finsetSum Finset.univ fun i _ ↦ hX_L2 m i).const_mul (m : ℝ)⁻¹
    have hY_mean : ∫ ω, Y ω ∂(P m) = μ_m := by
      simp only [Y, μ_m]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX_L2 m i).integrable one_le_two]
    have hY_var : ∫ ω, (Y ω - μ_m) ^ 2 ∂(P m) ≤ V_max / m := by
      rw [← hY_mean, ← variance_eq_integral hY_meas.aemeasurable]
      simp only [Y]
      rw [variance_const_mul, variance_sum_of_iIndepFun (hX_indep m) (hX_L2 m)]
      have hv := hvar_bdd m hm
      calc
        (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, variance (X m i) (P m)
            = (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, variance (X m i) (P m)) := by ring
        _ ≤ (m : ℝ)⁻¹ * V_max := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hmR.le)
        _ = V_max / m := by rw [div_eq_inv_mul]
    have hmarkov : δ ^ 2 * (P m).real E ≤ ∫ ω, (Y ω - μ_m) ^ 2 ∂(P m) := by
      have hsub : E ⊆ {ω | δ ^ 2 ≤ (Y ω - μ_m) ^ 2} := by
        intro ω hω
        dsimp only [E] at hω ⊢
        have := pow_le_pow_left₀ hδ.le hω.le 2
        simpa [sq_abs] using this
      calc
        δ ^ 2 * (P m).real E ≤ δ ^ 2 * (P m).real {ω | δ ^ 2 ≤ (Y ω - μ_m) ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg δ)
        _ ≤ ∫ ω, (Y ω - μ_m) ^ 2 ∂(P m) :=
          mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (hY_L2.sub (memLp_const μ_m)).integrable_sq (δ ^ 2)
    have hdiv : (P m).real E ≤ (V_max / m) / δ ^ 2 :=
      (le_div_iff₀' (sq_pos_of_pos hδ)).mpr (hmarkov.trans hY_var)
    rwa [div_div] at hdiv
  have hmain_le :
      (m : ℝ) * ∫ ω in E, (Y ω - μ_m) ^ 2 ∂(P m) ≤
        η * ((m : ℝ) ^ 2 * ∫ ω, (Ubar ω) ^ 4 ∂(P m)) + η⁻¹ * (P m).real E +
          2 * ((m : ℝ) * ∫ ω, (Vbar ω) ^ 2 ∂(P m)) := by
    have hY_sq_int : IntegrableOn (fun ω ↦ (Y ω - μ_m) ^ 2) E (P m) :=
      ((hUbar_L2.add hVbar_L2).integrable_sq.congr
        (Eventually.of_forall fun ω ↦ by simp only [Pi.add_apply, ← hY_split])).integrableOn
    have hU_sq_int := hUbar_L2.integrable_sq.integrableOn (s := E)
    have hV_sq_int := hVbar_L2.integrable_sq.integrableOn (s := E)
    have hstep1 : ∫ ω in E, (Y ω - μ_m) ^ 2 ∂(P m) ≤
        2 * ∫ ω in E, (Ubar ω) ^ 2 ∂(P m) + 2 * ∫ ω in E, (Vbar ω) ^ 2 ∂(P m) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hU_sq_int.const_mul 2) (hV_sq_int.const_mul 2)]
      refine integral_mono hY_sq_int ((hU_sq_int.const_mul 2).add (hV_sq_int.const_mul 2)) ?_
      intro ω; dsimp only; rw [hY_split ω]; nlinarith [sq_nonneg (Ubar ω - Vbar ω)]
    have hstep2 : (m : ℝ) * (2 * ∫ ω in E, (Ubar ω) ^ 2 ∂(P m)) ≤
        η * ((m : ℝ) ^ 2 * ∫ ω, (Ubar ω) ^ 4 ∂(P m)) + η⁻¹ * (P m).real E := by
      have hint_lhs : (m : ℝ) * (2 * ∫ ω in E, (Ubar ω) ^ 2 ∂(P m)) =
          ∫ ω in E, (2 * (m : ℝ) * (Ubar ω) ^ 2) ∂(P m) := by
        rw [integral_const_mul]; ring
      rw [hint_lhs]
      have hdom : IntegrableOn (fun ω ↦ η * ((m : ℝ) ^ 2 * (Ubar ω) ^ 4) + η⁻¹) E (P m) :=
        ((hUbar4_int.const_mul ((m : ℝ) ^ 2)).const_mul η).integrableOn.add
          (integrableOn_const (by simp))
      calc
        ∫ ω in E, (2 * (m : ℝ) * (Ubar ω) ^ 2) ∂(P m)
            ≤ ∫ ω in E, (η * ((m : ℝ) ^ 2 * (Ubar ω) ^ 4) + η⁻¹) ∂(P m) := by
              refine integral_mono (hU_sq_int.const_mul (2 * (m : ℝ))) hdom fun ω ↦ ?_
              have h := two_mul_le_weighted_sq hη_pos (a := (m : ℝ) * (Ubar ω) ^ 2) (b := 1)
              linarith [show ((m : ℝ) * (Ubar ω) ^ 2) ^ 2 = (m : ℝ) ^ 2 * (Ubar ω) ^ 4 by ring]
        _ = η * ((m : ℝ) ^ 2 * ∫ ω in E, (Ubar ω) ^ 4 ∂(P m)) + η⁻¹ * (P m).real E := by
              rw [integral_add (((hUbar4_int.const_mul ((m : ℝ) ^ 2)).const_mul η).integrableOn)
                (integrableOn_const (by simp)), integral_const_mul, integral_const_mul,
                setIntegral_const, smul_eq_mul, mul_comm ((P m).real E) η⁻¹]
        _ ≤ η * ((m : ℝ) ^ 2 * ∫ ω, (Ubar ω) ^ 4 ∂(P m)) + η⁻¹ * (P m).real E := by
              have hle := setIntegral_le_integral (s := E) hUbar4_int
                (Eventually.of_forall fun _ ↦ by positivity)
              linarith [mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hle (sq_nonneg (m : ℝ))) hη_pos.le]
    have hstep3 : ∫ ω in E, (Vbar ω) ^ 2 ∂(P m) ≤ ∫ ω, (Vbar ω) ^ 2 ∂(P m) :=
      setIntegral_le_integral hVbar_L2.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hstep1 hmR.le,
      mul_le_mul_of_nonneg_left hstep3 hmR.le]
  have hterm1 : η * ((m : ℝ) ^ 2 * ∫ ω, (Ubar ω) ^ 4 ∂(P m)) ≤ ε / 4 := by
    calc
      η * ((m : ℝ) ^ 2 * ∫ ω, (Ubar ω) ^ 4 ∂(P m)) ≤ η * (3 * B ^ 4) :=
        mul_le_mul_of_nonneg_left hUbar4_bound hη_pos.le
      _ = ε / 4 := by simp only [η]; field_simp [hB_pos.ne']; ring
  have hterm2 : η⁻¹ * (P m).real E < ε / 4 := by
    have h1 : η⁻¹ * (V_max / ((m : ℝ) * δ ^ 2)) < ε / 4 := by
      have hmul := (div_lt_iff₀ (mul_pos hε (sq_pos_of_pos hδ))).mp hm_gt
      rw [mul_div_assoc', div_lt_iff₀ (mul_pos hmR (sq_pos_of_pos hδ))]
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hCheb (inv_nonneg.mpr hη_pos.le)) h1
  linarith

/-! ### Factored Taylor remainder & `L²` convergence helpers -/

/-- Derivative and MVT quadratic remainder bounds for `f(x) = x ^ (-τ⁻¹)` on `[c₀, ∞)`. -/
private lemma rpow_neg_inv_taylor_bounds {τ c₀ : ℝ} (hτ : 0 < τ) (hc₀ : 0 < c₀) :
    let f : ℝ → ℝ := fun x ↦ x ^ (-τ⁻¹)
    let f' : ℝ → ℝ := fun x ↦ -τ⁻¹ * x ^ (-τ⁻¹ - 1)
    let M₁ : ℝ := τ⁻¹ * c₀ ^ (-τ⁻¹ - 1)
    let M₂ : ℝ := τ⁻¹ * (τ⁻¹ + 1) * c₀ ^ (-τ⁻¹ - 2)
    (∀ x, c₀ ≤ x → |f' x| ≤ M₁) ∧
      (∀ x y, c₀ ≤ x → c₀ ≤ y → |f y - f x| ≤ M₁ * |y - x|) ∧
      (∀ x y, c₀ ≤ x → c₀ ≤ y → |f y - f x - f' x * (y - x)| ≤ M₂ * (y - x) ^ 2) := by
  intro f f' M₁ M₂
  let f'' : ℝ → ℝ := fun x ↦ τ⁻¹ * (τ⁻¹ + 1) * x ^ (-τ⁻¹ - 2)
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := fun x hx ↦ by
    simpa [f, f'] using Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := -τ⁻¹)
  have hf'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f' (f'' x) x := fun x hx ↦ by
    have hd := (Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := -τ⁻¹ - 1)).const_mul (-τ⁻¹)
    refine hd.congr_deriv ?_
    have hexp : -τ⁻¹ - 1 - 1 = -τ⁻¹ - 2 := by ring
    rw [hexp]; simp only [f'']; ring
  have hM₂_pos : 0 < M₂ := by positivity
  have hrpow_neg_anti : ∀ {r x y : ℝ}, 0 < r → 0 < x → x ≤ y → y ^ (-r) ≤ x ^ (-r) := by
    intro r x y hr hx hxy
    rw [Real.rpow_neg (hx.trans_le hxy).le, Real.rpow_neg hx.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx r) (Real.rpow_le_rpow hx.le hxy hr.le)
  have hf'_bound : ∀ x : ℝ, c₀ ≤ x → |f' x| ≤ M₁ := fun x hx ↦ by
    simp only [f', abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hτ),
      abs_of_pos (Real.rpow_pos_of_pos (hc₀.trans_le hx) _), M₁,
      show -τ⁻¹ - 1 = -(τ⁻¹ + 1) by ring]
    exact mul_le_mul_of_nonneg_left (hrpow_neg_anti (by positivity) hc₀ hx) (inv_nonneg.mpr hτ.le)
  have hf''_bound : ∀ x : ℝ, c₀ ≤ x → |f'' x| ≤ M₂ := fun x hx ↦ by
    simp only [f'', abs_mul, abs_of_pos (inv_pos.mpr hτ), abs_of_pos (by positivity : 0 < τ⁻¹ + 1),
      abs_of_pos (Real.rpow_pos_of_pos (hc₀.trans_le hx) _), M₂,
      show -τ⁻¹ - 2 = -(τ⁻¹ + 2) by ring]
    exact mul_le_mul_of_nonneg_left (hrpow_neg_anti (by positivity) hc₀ hx) (by positivity)
  have hf_lip : ∀ x y : ℝ, c₀ ≤ x → c₀ ≤ y → |f y - f x| ≤ M₁ * |y - x| := fun x y hx hy ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (s := Ici c₀) (fun t ht ↦ (hf_deriv t (hc₀.trans_le ht)).hasDerivWithinAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hf'_bound t ht) (convex_Ici c₀) hx hy
  have hf'_lip : ∀ x y : ℝ, c₀ ≤ x → c₀ ≤ y → |f' y - f' x| ≤ M₂ * |y - x| := fun x y hx hy ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f') (f' := f'') (s := Ici c₀)
      (fun t ht ↦ (hf'_deriv t (hc₀.trans_le ht)).hasDerivWithinAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hf''_bound t ht) (convex_Ici c₀) hx hy
  have hrem_quad : ∀ x y : ℝ, c₀ ≤ x → c₀ ≤ y →
      |f y - f x - f' x * (y - x)| ≤ M₂ * (y - x) ^ 2 := by
    intro x y hx hy
    let g : ℝ → ℝ := fun t ↦ f t - f x - f' x * (t - x)
    let g' : ℝ → ℝ := fun t ↦ f' t - f' x
    have hg_deriv : ∀ t ∈ uIcc x y, HasDerivWithinAt g (g' t) (uIcc x y) t := by
      intro t ht
      have htc : c₀ ≤ t := le_trans (le_min hx hy) ht.1
      have hd1 := hf_deriv t (hc₀.trans_le htc)
      have hd2 : HasDerivAt (fun s ↦ f' x * (s - x)) (f' x) t := by
        simpa using ((hasDerivAt_id t).sub_const x).const_mul (f' x)
      exact ((hd1.sub_const (f x)).sub hd2).hasDerivWithinAt
    have hg'_bound : ∀ t ∈ uIcc x y, ‖g' t‖ ≤ M₂ * |y - x| := by
      intro t ht
      have htc : c₀ ≤ t := le_trans (le_min hx hy) ht.1
      rw [Real.norm_eq_abs]
      have h1 := hf'_lip x t hx htc
      have htx : |t - x| ≤ |y - x| := by
        rcases le_total x y with hxy | hyx
        · rw [uIcc_of_le hxy] at ht
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
          linarith [ht.2]
        · rw [uIcc_of_ge hyx] at ht
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hyx)]
          linarith [ht.1]
      exact h1.trans (mul_le_mul_of_nonneg_left htx hM₂_pos.le)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg'_bound
      (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
    have hgx : g x = 0 := by simp [g]
    rw [hgx, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    simpa [g, mul_assoc, sq_abs, sq] using hmvt
  exact ⟨hf'_bound, hf_lip, hrem_quad⟩

/-- Deterministic three-region pointwise bound for `m * (f(y) - f(μ₀) - f'(μ₀) * (y - μ₀))²`. -/
private lemma rpow_taylor_three_region_bound {τ μ μ₀ m y δ η' : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hμ_lo : μ / 2 ≤ μ₀) (hμ_hi : μ₀ ≤ 2 * μ)
    (hm : 0 < m) (hy : 0 < y) (hδ : 0 < δ) (hη' : 0 < η') :
    let c₀ : ℝ := μ / 4
    let M₁ : ℝ := τ⁻¹ * c₀ ^ (-τ⁻¹ - 1)
    let M₂ : ℝ := τ⁻¹ * (τ⁻¹ + 1) * c₀ ^ (-τ⁻¹ - 2)
    let K : ℝ := c₀ ^ (-τ⁻¹) + 2 * M₁ * μ
    let r : ℝ := y ^ (-τ⁻¹) - μ₀ ^ (-τ⁻¹) - (-τ⁻¹ * μ₀ ^ (-τ⁻¹ - 1)) * (y - μ₀)
    m * r ^ 2 ≤
      M₂ ^ 2 * δ ^ 2 * (m * (y - μ₀) ^ 2) +
        (if δ < |y - μ₀| then 4 * M₁ ^ 2 * (m * (y - μ₀) ^ 2) else 0) +
        (η' * y ^ (-(4 / τ)) + if y ≤ μ₀ / 2 then η'⁻¹ * m ^ 2 + 2 * K ^ 2 * m else 0) := by
  intro c₀ M₁ M₂ K r
  have hc₀ : 0 < c₀ := by positivity
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_pos : 0 < M₂ := by positivity
  have hK_pos : 0 < K := by positivity
  have hμ₀_pos : 0 < μ₀ := by linarith
  have hc₀_le_half : c₀ ≤ μ₀ / 2 := by simp only [c₀]; linarith
  have hc₀_le_μ₀ : c₀ ≤ μ₀ := hc₀_le_half.trans (by linarith)
  obtain ⟨hf'_bound, hf_lip, hrem_quad⟩ := rpow_neg_inv_taylor_bounds hτ hc₀
  have h1_nn : 0 ≤ M₂ ^ 2 * δ ^ 2 * (m * (y - μ₀) ^ 2) := by positivity
  have h2_nn : 0 ≤ if δ < |y - μ₀| then 4 * M₁ ^ 2 * (m * (y - μ₀) ^ 2) else 0 := by
    split_ifs <;> positivity
  have h3_nn : 0 ≤ η' * y ^ (-(4 / τ)) +
      if y ≤ μ₀ / 2 then η'⁻¹ * m ^ 2 + 2 * K ^ 2 * m else 0 := by
    have ha : 0 ≤ η' * y ^ (-(4 / τ)) := mul_nonneg hη'.le (Real.rpow_pos_of_pos hy _).le
    split_ifs <;> positivity
  by_cases hlow : y ≤ μ₀ / 2
  · have hf_mu_le : μ₀ ^ (-τ⁻¹) ≤ c₀ ^ (-τ⁻¹) := by
      rw [Real.rpow_neg hμ₀_pos.le, Real.rpow_neg hc₀.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc₀ _)
        (Real.rpow_le_rpow hc₀.le hc₀_le_μ₀ (inv_nonneg.mpr hτ.le))
    have hf'_mu_le : |-τ⁻¹ * μ₀ ^ (-τ⁻¹ - 1)| ≤ M₁ := hf'_bound μ₀ hc₀_le_μ₀
    have hdiff_le : |y - μ₀| ≤ 2 * μ := by rw [abs_of_nonpos (by linarith)]; linarith
    have hR_abs : |r| ≤ y ^ (-τ⁻¹) + K := by
      have h1 : |r| ≤ |y ^ (-τ⁻¹)| + |μ₀ ^ (-τ⁻¹)| + |-τ⁻¹ * μ₀ ^ (-τ⁻¹ - 1)| * |y - μ₀| := by
        calc
          |r| ≤ |y ^ (-τ⁻¹) - μ₀ ^ (-τ⁻¹)| + |(-τ⁻¹ * μ₀ ^ (-τ⁻¹ - 1)) * (y - μ₀)| := abs_sub _ _
          _ ≤ |y ^ (-τ⁻¹)| + |μ₀ ^ (-τ⁻¹)| + |-τ⁻¹ * μ₀ ^ (-τ⁻¹ - 1)| * |y - μ₀| := by
            rw [abs_mul]; linarith [abs_sub (y ^ (-τ⁻¹)) (μ₀ ^ (-τ⁻¹))]
      rw [abs_of_pos (Real.rpow_pos_of_pos hy _), abs_of_pos (Real.rpow_pos_of_pos hμ₀_pos _)] at h1
      have h2 := mul_le_mul hf'_mu_le hdiff_le (abs_nonneg _) hM₁_pos.le
      simp only [K]; linarith
    have hR_sq_le : r ^ 2 ≤ 2 * (y ^ (-τ⁻¹)) ^ 2 + 2 * K ^ 2 := by
      have h1 : r ^ 2 ≤ (y ^ (-τ⁻¹) + K) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hR_abs 2
      nlinarith [sq_nonneg (y ^ (-τ⁻¹) - K)]
    have hsq_rpow : (y ^ (-τ⁻¹)) ^ 4 = y ^ (-(4 / τ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; congr 1; ring
    have hAM : 2 * m * (y ^ (-τ⁻¹)) ^ 2 ≤ η' * y ^ (-(4 / τ)) + η'⁻¹ * m ^ 2 := by
      have h := two_mul_le_weighted_sq hη' (a := (y ^ (-τ⁻¹)) ^ 2) (b := m)
      rw [← pow_mul, hsq_rpow] at h
      linarith
    have hmulR : m * r ^ 2 ≤ 2 * m * (y ^ (-τ⁻¹)) ^ 2 + 2 * K ^ 2 * m := by
      have := mul_le_mul_of_nonneg_left hR_sq_le hm.le; linarith
    simp only [hlow, ↓reduceIte]; linarith
  · have hy_ge : c₀ ≤ y := hc₀_le_half.trans (le_of_not_ge hlow)
    by_cases hld : δ < |y - μ₀|
    · have hlip := hf_lip μ₀ y hc₀_le_μ₀ hy_ge
      have hf'_mu_le : |-τ⁻¹ * μ₀ ^ (-τ⁻¹ - 1)| ≤ M₁ := hf'_bound μ₀ hc₀_le_μ₀
      have hR_abs : |r| ≤ 2 * M₁ * |y - μ₀| := by
        calc
          |r| ≤ |y ^ (-τ⁻¹) - μ₀ ^ (-τ⁻¹)| + |(-τ⁻¹ * μ₀ ^ (-τ⁻¹ - 1)) * (y - μ₀)| := abs_sub _ _
          _ ≤ M₁ * |y - μ₀| + M₁ * |y - μ₀| := by
            rw [abs_mul]
            exact add_le_add hlip (mul_le_mul_of_nonneg_right hf'_mu_le (abs_nonneg _))
          _ = 2 * M₁ * |y - μ₀| := by ring
      have hR_sq_le : r ^ 2 ≤ 4 * M₁ ^ 2 * (y - μ₀) ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hR_abs 2
        have h2 : (2 * M₁ * |y - μ₀|) ^ 2 = 4 * M₁ ^ 2 * (y - μ₀) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]; ring
        rw [sq_abs, h2] at h1; exact h1
      have hle2 : m * r ^ 2 ≤ 4 * M₁ ^ 2 * (m * (y - μ₀) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hR_sq_le hm.le; linarith
      simp only [hld, ↓reduceIte]; linarith
    · have hle_δ : |y - μ₀| ≤ δ := not_lt.mp hld
      have hquad := hrem_quad μ₀ y hc₀_le_μ₀ hy_ge
      have hR_abs : |r| ≤ M₂ * δ * |y - μ₀| := by
        have h1 : (y - μ₀) ^ 2 ≤ δ * |y - μ₀| := by
          rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hle_δ (abs_nonneg _)
        calc
          |r| ≤ M₂ * (y - μ₀) ^ 2 := hquad
          _ ≤ M₂ * (δ * |y - μ₀|) := mul_le_mul_of_nonneg_left h1 hM₂_pos.le
          _ = M₂ * δ * |y - μ₀| := by ring
      have hR_sq_le : r ^ 2 ≤ M₂ ^ 2 * δ ^ 2 * (y - μ₀) ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hR_abs 2
        simpa [mul_pow, sq_abs] using h1
      have hle1 : m * r ^ 2 ≤ M₂ ^ 2 * δ ^ 2 * (m * (y - μ₀) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hR_sq_le hm.le; linarith
      linarith

/-- Step 1 of `asymp_indep_array`: eventual `L²` integrability of `Y_m ^ (-τ⁻¹)` and
`m * ∫ (R_m)^2 → 0` for the first-order Taylor remainder `R_m`. -/
private lemma asymp_indep_array_rem_sq_tendsto
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {X : ∀ m, Fin m → Ω m → ℝ} {τ μ α C_neg C_sq V_max : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hα : 0 < α) (hC_sq_pos : 0 < C_sq) (hV_pos : 0 < V_max)
    (hX_meas : ∀ m i, Measurable (X m i))
    (hX_pos : ∀ m i, ∀ᵐ ω ∂(P m), 0 < X m i ω)
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_L2 : ∀ m i, MemLp (X m i) 2 (P m))
    (hmean : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, X m i ω ∂(P m)) atTop (𝓝 μ))
    (hvar_bdd : ∀ m : ℕ, 0 < m → (m : ℝ)⁻¹ * ∑ i : Fin m, variance (X m i) (P m) ≤ V_max)
    (hneg : ∀ m (i : Fin m),
      Integrable (fun ω ↦ (X m i ω) ^ (-α)) (P m) ∧ ∫ ω, (X m i ω) ^ (-α) ∂(P m) ≤ C_neg)
    (hsq : ∀ m : ℕ, 0 < m → (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (X m i ω) ^ 2 ∂(P m) ≤ C_sq)
    (hUI : ∀ ε > 0, ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω in {ω | M < |X m i ω - ∫ ω', X m i ω' ∂(P m)|},
          (X m i ω - ∫ ω', X m i ω' ∂(P m)) ^ 2 ∂(P m) ≤ ε) :
    let f : ℝ → ℝ := fun x ↦ x ^ (-τ⁻¹)
    let f' : ℝ → ℝ := fun x ↦ -τ⁻¹ * x ^ (-τ⁻¹ - 1)
    let μ_seq : ℕ → ℝ := fun m ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, X m i ω ∂(P m)
    let Y : ∀ m, Ω m → ℝ := fun m ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, X m i ω
    let R : ∀ m, Ω m → ℝ := fun m ω ↦ f (Y m ω) - f (μ_seq m) - f' (μ_seq m) * (Y m ω - μ_seq m)
    (∀ m : ℕ, 0 < m → 4 / (τ * α) ≤ m → MemLp (fun ω ↦ f (Y m ω)) 2 (P m)) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) * ∫ ω, (R m ω) ^ 2 ∂(P m)) atTop (𝓝 0) := by
  intro f f' μ_seq Y R
  let c₀ : ℝ := μ / 4
  have hc₀ : 0 < c₀ := by positivity
  let M₁ : ℝ := τ⁻¹ * c₀ ^ (-τ⁻¹ - 1)
  let M₂ : ℝ := τ⁻¹ * (τ⁻¹ + 1) * c₀ ^ (-τ⁻¹ - 2)
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_pos : 0 < M₂ := by positivity
  obtain ⟨hf'_bound, hf_lip, hrem_quad⟩ := rpow_neg_inv_taylor_bounds hτ hc₀
  let C₄ : ℝ := (max C_neg 1) ^ (4 / (τ * α))
  have hC₄_pos : 0 < C₄ := by positivity
  have hY_neg4 : ∀ m : ℕ, 0 < m → 4 / (τ * α) ≤ m →
      Integrable (fun ω ↦ (Y m ω) ^ (-(4 / τ))) (P m) ∧
        ∫ ω, (Y m ω) ^ (-(4 / τ)) ∂(P m) ≤ C₄ := by
    intro m hm hm_ge
    have hge' : (4 / τ) / α ≤ m := by rwa [div_div]
    have hres := integral_mean_rpow_neg_le hm (hX_meas m) (hX_pos m) (hX_indep m) hα
      (by positivity : 0 < 4 / τ) hge' (hneg m)
    simpa [Y, C₄, div_div] using hres
  have hY_memLp2 : ∀ m : ℕ, 0 < m → 4 / (τ * α) ≤ m →
      MemLp (fun ω ↦ f (Y m ω)) 2 (P m) := by
    intro m hm hm_ge
    have hmeas_Y : Measurable (Y m) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas m i)
    have hmeas_fY : Measurable (fun ω ↦ f (Y m ω)) := hmeas_Y.pow_const (-τ⁻¹)
    have h4 := (hY_neg4 m hm hm_ge).1
    have h2_int : Integrable (fun ω ↦ (f (Y m ω)) ^ 2) (P m) := by
      refine (h4.add (integrable_const (1 : ℝ))).mono'
        (hmeas_fY.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_all_iff.mpr (hX_pos m)] with ω hω
      have hYpos : 0 < Y m ω := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm))
        (Finset.sum_pos (fun i _ ↦ hω i)
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsq_eq : (f (Y m ω)) ^ 2 = (Y m ω) ^ (-(2 / τ)) := by
        simp only [f, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
        congr 1; ring
      have hsq2 : ((Y m ω) ^ (-(2 / τ))) ^ 2 = (Y m ω) ^ (-(4 / τ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
        congr 1; ring
      rw [hsq_eq]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg ((Y m ω) ^ (-(2 / τ)) - 1), hsq2]
    exact (memLp_two_iff_integrable_sq hmeas_fY.aestronglyMeasurable).mpr h2_int
  refine ⟨hY_memLp2, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := Real.sqrt (ε / (4 * M₂ ^ 2 * V_max))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : M₂ ^ 2 * δ ^ 2 * V_max = ε / 4 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hM₂_pos.ne', hV_pos.ne']
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hmean (μ / 2) (by positivity)
  have htrunc := tendsto_mul_setIntegral_sq_large_dev hX_meas hX_indep hX_L2 hvar_bdd hUI
    hδ_pos
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp htrunc (ε / (16 * M₁ ^ 2)) (by positivity)
  obtain ⟨N3, hN3⟩ := exists_nat_gt (4 / (τ * α))
  let K : ℝ := c₀ ^ (-τ⁻¹) + 2 * M₁ * μ
  have hK_pos : 0 < K := by positivity
  let η' : ℝ := ε / (8 * C₄)
  have hη'_pos : 0 < η' := by positivity
  let c_ch : ℝ := μ ^ 2 / (32 * C_sq)
  have hc_ch : 0 < c_ch := by positivity
  have hpoly_exp : Tendsto
      (fun m : ℕ ↦ (η'⁻¹ * (m : ℝ) ^ 2 + 2 * K ^ 2 * (m : ℝ)) * Real.exp (-(c_ch * (m : ℝ))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-x)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h2 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hscale : Tendsto (fun m : ℕ ↦ c_ch * (m : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc_ch
    have hterm1 : Tendsto (fun m : ℕ ↦ η'⁻¹ * c_ch⁻¹ ^ 2 * ((c_ch * (m : ℝ)) ^ 2 *
        Real.exp (-(c_ch * (m : ℝ))))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (h1.comp hscale).const_mul (η'⁻¹ * c_ch⁻¹ ^ 2)
    have hterm2 : Tendsto (fun m : ℕ ↦ 2 * K ^ 2 * c_ch⁻¹ * ((c_ch * (m : ℝ)) *
        Real.exp (-(c_ch * (m : ℝ))))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (h2.comp hscale).const_mul (2 * K ^ 2 * c_ch⁻¹)
    have htot := hterm1.add hterm2
    rw [add_zero] at htot
    refine htot.congr fun m ↦ ?_
    field_simp [hc_ch.ne']
  obtain ⟨N4, hN4⟩ := Metric.tendsto_atTop.mp hpoly_exp (ε / 4) (by positivity)
  refine ⟨max (max N1 N2) (max (max N3 N4) 1), fun m hm_ge ↦ ?_⟩
  have hm1 : N1 ≤ m := by omega
  have hm2 : N2 ≤ m := by omega
  have hm3 : N3 ≤ m := by omega
  have hm4 : N4 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_neg4 : 4 / (τ * α) ≤ m := le_trans hN3.le (by exact_mod_cast hm3)
  have hμ_dist := hN1 m hm1
  rw [Real.dist_eq] at hμ_dist
  have hμ_lo : μ / 2 ≤ μ_seq m := by linarith [(abs_lt.mp hμ_dist).1]
  have hμ_hi : μ_seq m ≤ 2 * μ := by linarith [(abs_lt.mp hμ_dist).2]
  have hμ_pos : 0 < μ_seq m := by linarith
  have hfY_L2 : MemLp (fun ω ↦ f (Y m ω)) 2 (P m) := hY_memLp2 m hm_pos hm_neg4
  have hY_L2 : MemLp (Y m) 2 (P m) :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hX_L2 m i).const_mul (m : ℝ)⁻¹
  have hR_L2 : MemLp (R m) 2 (P m) :=
    (hfY_L2.sub (memLp_const _)).sub ((hY_L2.sub (memLp_const _)).const_mul (f' (μ_seq m)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg hmR.le (integral_nonneg fun _ ↦ sq_nonneg _))]
  let E_ld : Set (Ω m) := {ω | δ < |Y m ω - μ_seq m|}
  let A_lo : Set (Ω m) := {ω | Y m ω ≤ μ_seq m / 2}
  have hY_meas : Measurable (Y m) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas m i)
  have hEld_meas : MeasurableSet E_ld :=
    measurableSet_lt measurable_const ((hY_meas.sub measurable_const).norm)
  have hAlo_meas : MeasurableSet A_lo := measurableSet_le hY_meas measurable_const
  let G1 : Ω m → ℝ := fun ω ↦ M₂ ^ 2 * δ ^ 2 * ((m : ℝ) * (Y m ω - μ_seq m) ^ 2)
  let G2 : Ω m → ℝ := fun ω ↦
    E_ld.indicator (fun ω ↦ 4 * M₁ ^ 2 * ((m : ℝ) * (Y m ω - μ_seq m) ^ 2)) ω
  let G3 : Ω m → ℝ := fun ω ↦
    η' * (Y m ω) ^ (-(4 / τ)) +
      A_lo.indicator (fun _ ↦ η'⁻¹ * (m : ℝ) ^ 2 + 2 * K ^ 2 * (m : ℝ)) ω
  have hG1_int : Integrable G1 (P m) :=
    ((hY_L2.sub (memLp_const _)).integrable_sq.const_mul (m : ℝ)).const_mul (M₂ ^ 2 * δ ^ 2)
  have hG2_int : Integrable G2 (P m) :=
    (((hY_L2.sub (memLp_const _)).integrable_sq.const_mul (m : ℝ)).const_mul
      (4 * M₁ ^ 2)).indicator hEld_meas
  have hG3_int : Integrable G3 (P m) :=
    ((hY_neg4 m hm_pos hm_neg4).1.const_mul η').add
      ((integrable_const _).indicator hAlo_meas)
  have hG12_int : Integrable (fun ω ↦ G1 ω + G2 ω) (P m) := hG1_int.add hG2_int
  have hdom_ae : ∀ᵐ ω ∂(P m), (m : ℝ) * (R m ω) ^ 2 ≤ (G1 ω + G2 ω) + G3 ω := by
    filter_upwards [ae_all_iff.mpr (hX_pos m)] with ω hω
    have hYpos : 0 < Y m ω := mul_pos (inv_pos.mpr hmR)
      (Finset.sum_pos (fun i _ ↦ hω i)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm_pos)))
    have hb := rpow_taylor_three_region_bound hτ hμ hμ_lo hμ_hi hmR hYpos hδ_pos hη'_pos
    simpa only [G1, G2, G3, E_ld, A_lo, Set.indicator, mem_ofPred_eq, R, f, f', c₀, M₁, M₂, K]
      using hb
  have hint_le : (m : ℝ) * ∫ ω, (R m ω) ^ 2 ∂(P m) ≤
      (∫ ω, G1 ω ∂(P m)) + (∫ ω, G2 ω ∂(P m)) + ∫ ω, G3 ω ∂(P m) := by
    rw [← integral_const_mul, ← integral_add hG1_int hG2_int, ← integral_add hG12_int hG3_int]
    exact integral_mono_ae (hR_L2.integrable_sq.const_mul (m : ℝ)) (hG12_int.add hG3_int) hdom_ae
  have hY_var : (m : ℝ) * ∫ ω, (Y m ω - μ_seq m) ^ 2 ∂(P m) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, variance (X m i) (P m) := by
    have hY_mean : ∫ ω, Y m ω ∂(P m) = μ_seq m := by
      simp only [Y, μ_seq]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX_L2 m i).integrable one_le_two]
    rw [← hY_mean, ← variance_eq_integral hY_meas.aemeasurable]
    simp only [Y]
    rw [variance_const_mul, variance_sum_of_iIndepFun (hX_indep m) (hX_L2 m)]
    field_simp [hmR.ne']
  have hI1 : ∫ ω, G1 ω ∂(P m) ≤ ε / 4 := by
    simp only [G1]
    rw [integral_const_mul, integral_const_mul, hY_var, ← hδ_sq]
    exact mul_le_mul_of_nonneg_left (hvar_bdd m hm_pos) (by positivity)
  have hI2 : ∫ ω, G2 ω ∂(P m) < ε / 4 := by
    simp only [G2]
    rw [integral_indicator hEld_meas, integral_const_mul, integral_const_mul]
    have hd := hN2 m hm2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hmR.le (setIntegral_nonneg hEld_meas fun _ _ ↦ sq_nonneg _))] at hd
    have hmul := mul_lt_mul_of_pos_left hd (by positivity : 0 < 4 * M₁ ^ 2)
    have hval : 4 * M₁ ^ 2 * (ε / (16 * M₁ ^ 2)) = ε / 4 := by
      have : ∀ x : ℝ, x ≠ 0 → 4 * x ^ 2 * (ε / (16 * x ^ 2)) = ε / 4 := fun x hx ↦ by
        field_simp [hx]; ring
      exact this M₁ hM₁_pos.ne'
    linarith
  have hI3 : ∫ ω, G3 ω ∂(P m) < ε / 2 := by
    simp only [G3]
    rw [integral_add ((hY_neg4 m hm_pos hm_neg4).1.const_mul η')
      ((integrable_const _).indicator hAlo_meas), integral_const_mul,
      integral_indicator hAlo_meas, setIntegral_const, smul_eq_mul, mul_comm ((P m).real A_lo)]
    have hpartA : η' * ∫ ω, (Y m ω) ^ (-(4 / τ)) ∂(P m) ≤ ε / 8 := by
      calc
        η' * ∫ ω, (Y m ω) ^ (-(4 / τ)) ∂(P m) ≤ η' * C₄ :=
          mul_le_mul_of_nonneg_left (hY_neg4 m hm_pos hm_neg4).2 hη'_pos.le
        _ = ε / 8 := by
          have : ∀ x : ℝ, x ≠ 0 → ε / (8 * x) * x = ε / 8 := fun x hx ↦ by field_simp [hx]
          exact this C₄ hC₄_pos.ne'
    have hch : (P m).real A_lo ≤ Real.exp (-(m : ℝ) * (μ_seq m) ^ 2 / (8 * C_sq)) :=
      chernoff_mean_le_half hm_pos (hX_meas m)
        (fun i ↦ (hX_pos m i).mono fun _ h ↦ h.le) (hX_indep m) (hX_L2 m) hC_sq_pos (hsq m hm_pos)
        hμ_pos
    have hch_exp : (P m).real A_lo ≤ Real.exp (-(c_ch * (m : ℝ))) := by
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      have hsq_mu : (μ / 2) ^ 2 ≤ (μ_seq m) ^ 2 := pow_le_pow_left₀ (by positivity) hμ_lo 2
      have h1 : (m : ℝ) * (μ / 2) ^ 2 / (8 * C_sq) ≤ (m : ℝ) * (μ_seq m) ^ 2 / (8 * C_sq) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_mu hmR.le) (by positivity)
      have h2 : c_ch * (m : ℝ) = (m : ℝ) * (μ / 2) ^ 2 / (8 * C_sq) := by simp only [c_ch]; ring
      have h3 : -(m : ℝ) * (μ_seq m) ^ 2 / (8 * C_sq) = -((m : ℝ) * (μ_seq m) ^ 2 / (8 * C_sq)) :=
        by rw [← neg_div]; ring
      linarith
    have hd4 := hN4 m hm4
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd4
    have hpartB : (η'⁻¹ * (m : ℝ) ^ 2 + 2 * K ^ 2 * (m : ℝ)) * (P m).real A_lo < ε / 4 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hch_exp (by positivity)) hd4
    linarith
  linarith

/-- Measurable core of `asymp_indep_array`. -/
private lemma asymp_indep_array_measurable
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {X : ∀ m, Fin m → Ω m → ℝ} {τ μ σsq : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ)
    (hX_meas : ∀ m i, Measurable (X m i))
    (hX_pos : ∀ m i, ∀ᵐ ω ∂(P m), 0 < X m i ω)
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_L2 : ∀ m i, MemLp (X m i) 2 (P m))
    (hmean : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, X m i ω ∂(P m)) atTop (𝓝 μ))
    (hvar : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, variance (X m i) (P m)) atTop (𝓝 σsq))
    (hneg_mom : ∃ α : ℝ, 0 < α ∧ ∃ C_neg : ℝ, ∀ m (i : Fin m),
      Integrable (fun ω ↦ (X m i ω) ^ (-α)) (P m) ∧ ∫ ω, (X m i ω) ^ (-α) ∂(P m) ≤ C_neg)
    (hsq_bdd : ∃ C_sq : ℝ, 0 < C_sq ∧ ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (X m i ω) ^ 2 ∂(P m) ≤ C_sq)
    (hUI : ∀ ε > 0, ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω in {ω | M < |X m i ω - ∫ ω', X m i ω' ∂(P m)|},
          (X m i ω - ∫ ω', X m i ω' ∂(P m)) ^ 2 ∂(P m) ≤ ε) :
    Tendsto (fun m : ℕ ↦ ∫ ω, tGRAEstimatorStar m τ (X m) ω ∂(P m))
        atTop (𝓝 (μ ^ (-τ⁻¹))) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) * variance (tGRAEstimatorStar m τ (X m)) (P m))
        atTop (𝓝 (τ⁻¹ ^ 2 * μ ^ (-2 * τ⁻¹ - 2) * σsq)) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) * (∫ ω, tGRAEstimatorStar m τ (X m) ω ∂(P m) -
          ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, X m i ω ∂(P m)) ^ (-τ⁻¹)) ^ 2)
        atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (-τ⁻¹)
  let f' : ℝ → ℝ := fun x ↦ -τ⁻¹ * x ^ (-τ⁻¹ - 1)
  let μ_seq : ℕ → ℝ := fun m ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, X m i ω ∂(P m)
  let v_seq : ℕ → ℝ := fun m ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, variance (X m i) (P m)
  let Y : ∀ m, Ω m → ℝ := fun m ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, X m i ω
  let R : ∀ m, Ω m → ℝ := fun m ω ↦ f (Y m ω) - f (μ_seq m) - f' (μ_seq m) * (Y m ω - μ_seq m)
  obtain ⟨α, hα, C_neg, hneg⟩ := hneg_mom
  obtain ⟨C_sq, hC_sq_pos, hsq⟩ := hsq_bdd
  have hV_ex : ∃ V_max : ℝ, 0 < V_max ∧ ∀ m : ℕ, 0 < m → v_seq m ≤ V_max := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hvar 1 one_pos
    let M0 : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ v_seq
    refine ⟨max 1 (max (σsq + 1) M0), lt_of_lt_of_le one_pos (le_max_left _ _), fun m _ ↦ ?_⟩
    by_cases hmN : m < N + 1
    · exact (Finset.le_sup' v_seq (Finset.mem_range.mpr hmN)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · have hge : N ≤ m := by omega
      have hdist := hN m hge
      rw [Real.dist_eq] at hdist
      have hle : v_seq m ≤ σsq + 1 := by linarith [(abs_lt.mp hdist).2]
      exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨V_max, hV_pos, hvar_bdd⟩ := hV_ex
  let c₀ : ℝ := μ / 4
  have hc₀ : 0 < c₀ := by positivity
  let M₁ : ℝ := τ⁻¹ * c₀ ^ (-τ⁻¹ - 1)
  have hM₁_pos : 0 < M₁ := by positivity
  obtain ⟨hf'_bound, _, _⟩ := rpow_neg_inv_taylor_bounds hτ hc₀
  obtain ⟨hY_memLp2, hR_sq_tendsto⟩ := asymp_indep_array_rem_sq_tendsto hτ hμ hα hC_sq_pos hV_pos
    hX_meas hX_pos hX_indep hX_L2 hmean hvar_bdd hneg hsq hUI
  have hbias_sq : Tendsto (fun m : ℕ ↦ (m : ℝ) * (∫ ω, f (Y m ω) ∂(P m) - f (μ_seq m)) ^ 2)
      atTop (𝓝 0) := by
    obtain ⟨N3, hN3⟩ := exists_nat_gt (4 / (τ * α))
    refine squeeze_zero' (Eventually.of_forall fun m ↦ mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _))
      ?_ hR_sq_tendsto
    filter_upwards [eventually_ge_atTop (max N3 1)] with m hm
    have hm_pos : 0 < m := lt_of_lt_of_le one_pos ((le_max_right N3 1).trans hm)
    have hm_neg4 : 4 / (τ * α) ≤ m := le_trans hN3.le
      (by exact_mod_cast (le_max_left N3 1).trans hm)
    have hfY_L2 := hY_memLp2 m hm_pos hm_neg4
    have hY_L2 : MemLp (Y m) 2 (P m) :=
      (memLp_finsetSum Finset.univ fun i _ ↦ hX_L2 m i).const_mul (m : ℝ)⁻¹
    have hR_L2 : MemLp (R m) 2 (P m) :=
      (hfY_L2.sub (memLp_const _)).sub ((hY_L2.sub (memLp_const _)).const_mul (f' (μ_seq m)))
    have hY_mean : ∫ ω, Y m ω ∂(P m) = μ_seq m := by
      simp only [Y, μ_seq]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX_L2 m i).integrable one_le_two]
    have hR_mean : ∫ ω, R m ω ∂(P m) = ∫ ω, f (Y m ω) ∂(P m) - f (μ_seq m) := by
      simp only [R]
      have h1i : Integrable (fun ω ↦ f (Y m ω) - f (μ_seq m)) (P m) :=
        (hfY_L2.integrable one_le_two).sub (integrable_const _)
      have h2i : Integrable (fun ω ↦ f' (μ_seq m) * (Y m ω - μ_seq m)) (P m) :=
        ((hY_L2.integrable one_le_two).sub (integrable_const _)).const_mul _
      rw [integral_sub h1i h2i, integral_sub (hfY_L2.integrable one_le_two) (integrable_const _),
        integral_const_mul, integral_sub (hY_L2.integrable one_le_two) (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul, hY_mean, sub_self, mul_zero, sub_zero]
      rfl
    rw [← hR_mean]
    have hvar_nn : 0 ≤ variance (R m) (P m) := variance_nonneg _ _
    rw [variance_eq_sub hR_L2] at hvar_nn
    change 0 ≤ (∫ ω, (R m ω) ^ 2 ∂(P m)) - (∫ ω, R m ω ∂(P m)) ^ 2 at hvar_nn
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
  have hmean_lim : Tendsto (fun m : ℕ ↦ ∫ ω, f (Y m ω) ∂(P m)) atTop (𝓝 (f μ)) := by
    have hf_cont : ContinuousAt f μ :=
      (Real.hasDerivAt_rpow_const (Or.inl hμ.ne') (p := -τ⁻¹)).continuousAt
    have hfμ : Tendsto (fun m : ℕ ↦ f (μ_seq m)) atTop (𝓝 (f μ)) := hf_cont.tendsto.comp hmean
    have hdiff_zero : Tendsto (fun m : ℕ ↦ ∫ ω, f (Y m ω) ∂(P m) - f (μ_seq m)) atTop (𝓝 0) := by
      have hsq_tend : Tendsto (fun m : ℕ ↦ (∫ ω, f (Y m ω) ∂(P m) - f (μ_seq m)) ^ 2)
          atTop (𝓝 0) := by
        have hmul := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hbias_sq
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega)) _
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      rw [Real.sqrt_zero] at hsqrt
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact hsqrt.congr fun m ↦ by simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have hadd := hdiff_zero.add hfμ
    rw [zero_add] at hadd
    exact hadd.congr fun m ↦ sub_add_cancel _ _
  have hvar_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) * variance (fun ω ↦ f (Y m ω)) (P m))
      atTop (𝓝 (τ⁻¹ ^ 2 * μ ^ (-2 * τ⁻¹ - 2) * σsq)) := by
    have hlim_val : (f' μ) ^ 2 * σsq = τ⁻¹ ^ 2 * μ ^ (-2 * τ⁻¹ - 2) * σsq := by
      simp only [f', mul_pow, neg_sq, ← Real.rpow_natCast, ← Real.rpow_mul hμ.le]
      congr 2; congr 1; ring
    rw [← hlim_val]
    have hf'_cont : ContinuousAt f' μ :=
      ((Real.hasDerivAt_rpow_const (Or.inl hμ.ne') (p := -τ⁻¹ - 1)).const_mul (-τ⁻¹)).continuousAt
    have hmain : Tendsto (fun m : ℕ ↦ (f' (μ_seq m)) ^ 2 * v_seq m) atTop
        (𝓝 ((f' μ) ^ 2 * σsq)) := ((hf'_cont.tendsto.comp hmean).pow 2).mul hvar
    have hdiff_zero : Tendsto (fun m : ℕ ↦ (m : ℝ) * variance (fun ω ↦ f (Y m ω)) (P m) -
        (f' (μ_seq m)) ^ 2 * v_seq m) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N3, hN3⟩ := exists_nat_gt (4 / (τ * α))
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hmean (μ / 2) (by positivity)
      let L_max : ℝ := M₁ ^ 2 * V_max
      have hL_pos : 0 < L_max := by positivity
      let η_v : ℝ := ε / (4 * L_max)
      have hηv_pos : 0 < η_v := by positivity
      let δ_r : ℝ := min (ε / 4) (η_v * ε / 4)
      have hδr_pos : 0 < δ_r := lt_min (by positivity) (by positivity)
      obtain ⟨N_r, hN_r⟩ := Metric.tendsto_atTop.mp hR_sq_tendsto δ_r hδr_pos
      refine ⟨max (max N1 N_r) (max N3 1), fun m hm_ge ↦ ?_⟩
      have hm1 : N1 ≤ m := by omega
      have hmr : N_r ≤ m := by omega
      have hm3 : N3 ≤ m := by omega
      have hm_pos : 0 < m := by omega
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hm_neg4 : 4 / (τ * α) ≤ m := le_trans hN3.le (by exact_mod_cast hm3)
      have hμ_dist := hN1 m hm1
      rw [Real.dist_eq] at hμ_dist
      have hc₀_le_μ : c₀ ≤ μ_seq m := by simp only [c₀]; linarith [(abs_lt.mp hμ_dist).1]
      have hfY_L2 := hY_memLp2 m hm_pos hm_neg4
      have hY_L2 : MemLp (Y m) 2 (P m) :=
        (memLp_finsetSum Finset.univ fun i _ ↦ hX_L2 m i).const_mul (m : ℝ)⁻¹
      let L_m : Ω m → ℝ := fun ω ↦ f' (μ_seq m) * (Y m ω - μ_seq m)
      have hL_L2 : MemLp L_m 2 (P m) := (hY_L2.sub (memLp_const _)).const_mul (f' (μ_seq m))
      have hR_L2 : MemLp (R m) 2 (P m) := (hfY_L2.sub (memLp_const _)).sub hL_L2
      have hY_meas : Measurable (Y m) :=
        measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas m i)
      have hvar_L : (m : ℝ) * variance L_m (P m) = (f' (μ_seq m)) ^ 2 * v_seq m := by
        simp only [L_m]
        rw [variance_const_mul, variance_sub_const hY_meas.aestronglyMeasurable]
        simp only [Y, v_seq]
        rw [variance_const_mul, variance_sum_of_iIndepFun (hX_indep m) (hX_L2 m)]
        field_simp [hmR.ne']
      have hvar_split : variance (fun ω ↦ f (Y m ω)) (P m) =
          variance L_m (P m) + 2 * covariance L_m (R m) (P m) + variance (R m) (P m) := by
        have h1 : variance (fun ω ↦ f (Y m ω)) (P m) = variance (L_m + R m) (P m) := by
          have heq : L_m + R m = fun ω ↦ f (Y m ω) - f (μ_seq m) := by
            ext ω; simp only [Pi.add_apply, L_m, R]; ring
          rw [heq, variance_sub_const hfY_L2.aestronglyMeasurable]
        rw [h1, variance_add hL_L2 hR_L2]
      have hvarR_le : variance (R m) (P m) ≤ ∫ ω, (R m ω) ^ 2 ∂(P m) := by
        rw [variance_eq_sub hR_L2]
        change (∫ ω, (R m ω) ^ 2 ∂(P m)) - (∫ ω, R m ω ∂(P m)) ^ 2 ≤ _
        linarith [sq_nonneg (∫ ω, R m ω ∂(P m))]
      have hcov_bound : |2 * covariance L_m (R m) (P m)| ≤
          η_v * variance L_m (P m) + η_v⁻¹ * variance (R m) (P m) := by
        let aL : Ω m → ℝ := fun ω ↦ Real.sqrt η_v * L_m ω
        let bR : Ω m → ℝ := fun ω ↦ (Real.sqrt η_v)⁻¹ * R m ω
        have hpos1 : 0 ≤ variance (aL + bR) (P m) := variance_nonneg _ _
        have hpos2 : 0 ≤ variance (aL - bR) (P m) := variance_nonneg _ _
        have hsq1 : Real.sqrt η_v ^ 2 = η_v := Real.sq_sqrt hηv_pos.le
        have hsq2 : (Real.sqrt η_v)⁻¹ ^ 2 = η_v⁻¹ := by rw [inv_pow, hsq1]
        have hmul : Real.sqrt η_v * (Real.sqrt η_v)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hηv_pos).ne'
        rw [variance_add (hL_L2.const_mul _) (hR_L2.const_mul _),
          variance_const_mul (Real.sqrt η_v) L_m, variance_const_mul (Real.sqrt η_v)⁻¹ (R m),
          covariance_const_mul_left, covariance_const_mul_right,
          hsq1, hsq2, ← mul_assoc (Real.sqrt η_v), hmul, one_mul] at hpos1
        rw [variance_sub (hL_L2.const_mul _) (hR_L2.const_mul _),
          variance_const_mul (Real.sqrt η_v) L_m, variance_const_mul (Real.sqrt η_v)⁻¹ (R m),
          covariance_const_mul_left, covariance_const_mul_right,
          hsq1, hsq2, ← mul_assoc (Real.sqrt η_v), hmul, one_mul] at hpos2
        rw [abs_le]; constructor <;> linarith
      have hL_le : (m : ℝ) * variance L_m (P m) ≤ L_max := by
        rw [hvar_L]
        have hf1 : (f' (μ_seq m)) ^ 2 ≤ M₁ ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hf'_bound (μ_seq m) hc₀_le_μ) 2
          rwa [sq_abs] at h1
        exact mul_le_mul hf1 (hvar_bdd m hm_pos)
          (mul_nonneg (inv_nonneg.mpr hmR.le) (Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _))
          (sq_nonneg _)
      have hr_lt := hN_r m hmr
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hmR.le (integral_nonneg fun _ ↦ sq_nonneg _))] at hr_lt
      have hmVarR_lt : (m : ℝ) * variance (R m) (P m) < δ_r :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hvarR_le hmR.le) hr_lt
      have hdiff_eq : (m : ℝ) * variance (fun ω ↦ f (Y m ω)) (P m) -
          (f' (μ_seq m)) ^ 2 * v_seq m =
          (m : ℝ) * (2 * covariance L_m (R m) (P m)) + (m : ℝ) * variance (R m) (P m) := by
        rw [hvar_split, ← hvar_L]; ring
      rw [Real.dist_eq, sub_zero, hdiff_eq]
      have hterm1 : η_v * ((m : ℝ) * variance L_m (P m)) ≤ ε / 4 :=
        (mul_le_mul_of_nonneg_left hL_le hηv_pos.le).trans_eq
          ((fun x (hx : x ≠ 0) ↦ show ε / (4 * x) * x = ε / 4 by field_simp [hx]) L_max hL_pos.ne')
      have hterm2 : η_v⁻¹ * ((m : ℝ) * variance (R m) (P m)) < ε / 4 :=
        (mul_lt_mul_of_pos_left (lt_of_lt_of_le hmVarR_lt (min_le_right _ _))
          (inv_pos.mpr hηv_pos)).trans_eq
          ((fun x (hx : x ≠ 0) ↦ show x⁻¹ * (x * ε / 4) = ε / 4 by field_simp [hx]) η_v hηv_pos.ne')
      have hterm3 : (m : ℝ) * variance (R m) (P m) < ε / 4 :=
        lt_of_lt_of_le hmVarR_lt (min_le_left _ _)
      have habs_cov : |(m : ℝ) * (2 * covariance L_m (R m) (P m))| ≤
          η_v * ((m : ℝ) * variance L_m (P m)) + η_v⁻¹ * ((m : ℝ) * variance (R m) (P m)) := by
        rw [abs_mul, abs_of_pos hmR]
        linarith [mul_le_mul_of_nonneg_left hcov_bound hmR.le]
      calc
        |(m : ℝ) * (2 * covariance L_m (R m) (P m)) + (m : ℝ) * variance (R m) (P m)|
            ≤ |(m : ℝ) * (2 * covariance L_m (R m) (P m))| + |(m : ℝ) * variance (R m) (P m)| :=
              abs_add_le _ _
        _ = |(m : ℝ) * (2 * covariance L_m (R m) (P m))| + (m : ℝ) * variance (R m) (P m) := by
              rw [abs_of_nonneg (mul_nonneg hmR.le (variance_nonneg _ _))]
        _ < ε := by linarith
    have hadd := hdiff_zero.add hmain
    rw [zero_add] at hadd
    exact hadd.congr fun m ↦ sub_add_cancel _ _
  exact ⟨hmean_lim, hvar_lim, hbias_sq⟩

/-! ### Public triangular-array delta-method theorem -/

/-- General independent triangular-array delta-method theorem for `Y_m ^ (-τ⁻¹)`.
Accepts `AEMeasurable` triangular arrays and applies both to i.i.d. `τ`-scale-invariant sequences
(Theorem 2 / LogLog Theorem 3) and to independent non-identically-distributed subsketches
(PCSA Theorem 4). -/
theorem asymp_indep_array
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {X : ∀ m, Fin m → Ω m → ℝ} {τ μ σsq : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ)
    (hX_meas : ∀ m i, AEMeasurable (X m i) (P m))
    (hX_pos : ∀ m i, ∀ᵐ ω ∂(P m), 0 < X m i ω)
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_L2 : ∀ m i, MemLp (X m i) 2 (P m))
    (hmean : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, X m i ω ∂(P m)) atTop (𝓝 μ))
    (hvar : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, variance (X m i) (P m)) atTop (𝓝 σsq))
    (hneg_mom : ∃ α : ℝ, 0 < α ∧ ∃ C_neg : ℝ, ∀ m (i : Fin m),
      Integrable (fun ω ↦ (X m i ω) ^ (-α)) (P m) ∧ ∫ ω, (X m i ω) ^ (-α) ∂(P m) ≤ C_neg)
    (hsq_bdd : ∃ C_sq : ℝ, 0 < C_sq ∧ ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (X m i ω) ^ 2 ∂(P m) ≤ C_sq)
    (hUI : ∀ ε > 0, ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω in {ω | M < |X m i ω - ∫ ω', X m i ω' ∂(P m)|},
          (X m i ω - ∫ ω', X m i ω' ∂(P m)) ^ 2 ∂(P m) ≤ ε) :
    Tendsto (fun m : ℕ ↦ ∫ ω, tGRAEstimatorStar m τ (X m) ω ∂(P m))
        atTop (𝓝 (μ ^ (-τ⁻¹))) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) * variance (tGRAEstimatorStar m τ (X m)) (P m))
        atTop (𝓝 (τ⁻¹ ^ 2 * μ ^ (-2 * τ⁻¹ - 2) * σsq)) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) * (∫ ω, tGRAEstimatorStar m τ (X m) ω ∂(P m) -
          ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, X m i ω ∂(P m)) ^ (-τ⁻¹)) ^ 2)
        atTop (𝓝 0) := by
  let X' : ∀ m, Fin m → Ω m → ℝ := fun m i ↦ (hX_meas m i).mk (X m i)
  have hX'_meas : ∀ m i, Measurable (X' m i) := fun m i ↦ (hX_meas m i).measurable_mk
  have hX_eq : ∀ m i, X m i =ᵐ[P m] X' m i := fun m i ↦ (hX_meas m i).ae_eq_mk
  have hX'_pos : ∀ m i, ∀ᵐ ω ∂(P m), 0 < X' m i ω := fun m i ↦ by
    filter_upwards [hX_pos m i, hX_eq m i] with ω hp heq; rwa [← heq]
  have hX'_indep : ∀ m, iIndepFun (X' m) (P m) := fun m ↦
    (iIndepFun_congr (hX_eq m)).mp (hX_indep m)
  have hX'_L2 : ∀ m i, MemLp (X' m i) 2 (P m) := fun m i ↦
    (hX_L2 m i).ae_eq (hX_eq m i)
  have hint_eq : ∀ m i, ∫ ω, X' m i ω ∂(P m) = ∫ ω, X m i ω ∂(P m) := fun m i ↦
    integral_congr_ae (hX_eq m i).symm
  have hvar_eq : ∀ m i, variance (X' m i) (P m) = variance (X m i) (P m) := fun m i ↦
    variance_congr (hX_eq m i).symm
  have hmean' : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, X' m i ω ∂(P m))
      atTop (𝓝 μ) := by simpa [hint_eq] using hmean
  have hvar' : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, variance (X' m i) (P m))
      atTop (𝓝 σsq) := by simpa [hvar_eq] using hvar
  have hneg_mom' : ∃ α : ℝ, 0 < α ∧ ∃ C_neg : ℝ, ∀ m (i : Fin m),
      Integrable (fun ω ↦ (X' m i ω) ^ (-α)) (P m) ∧ ∫ ω, (X' m i ω) ^ (-α) ∂(P m) ≤ C_neg := by
    obtain ⟨α, hα, C_neg, hneg⟩ := hneg_mom
    refine ⟨α, hα, C_neg, fun m i ↦ ?_⟩
    have hpow_eq : (fun ω ↦ (X m i ω) ^ (-α)) =ᵐ[P m] (fun ω ↦ (X' m i ω) ^ (-α)) := by
      filter_upwards [hX_eq m i] with ω heq; rw [heq]
    exact ⟨(hneg m i).1.congr hpow_eq, (integral_congr_ae hpow_eq.symm).le.trans (hneg m i).2⟩
  have hsq_bdd' : ∃ C_sq : ℝ, 0 < C_sq ∧ ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (X' m i ω) ^ 2 ∂(P m) ≤ C_sq := by
    obtain ⟨C_sq, hC, hsq⟩ := hsq_bdd
    refine ⟨C_sq, hC, fun m hm ↦ ?_⟩
    have hsq_eq : ∀ i : Fin m, ∫ ω, (X' m i ω) ^ 2 ∂(P m) = ∫ ω, (X m i ω) ^ 2 ∂(P m) := fun i ↦
      integral_congr_ae (by filter_upwards [hX_eq m i] with ω heq; rw [heq])
    simpa [hsq_eq] using hsq m hm
  have hUI' : ∀ ε > 0, ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω in {ω | M < |X' m i ω - ∫ ω', X' m i ω' ∂(P m)|},
          (X' m i ω - ∫ ω', X' m i ω' ∂(P m)) ^ 2 ∂(P m) ≤ ε := by
    intro ε hε
    obtain ⟨M, hM, hUI_m⟩ := hUI ε hε
    refine ⟨M, hM, fun m hm ↦ ?_⟩
    have hterm_eq : ∀ i : Fin m,
        ∫ ω in {ω | M < |X' m i ω - ∫ ω', X' m i ω' ∂(P m)|},
          (X' m i ω - ∫ ω', X' m i ω' ∂(P m)) ^ 2 ∂(P m) =
        ∫ ω in {ω | M < |X m i ω - ∫ ω', X m i ω' ∂(P m)|},
          (X m i ω - ∫ ω', X m i ω' ∂(P m)) ^ 2 ∂(P m) := by
      intro i
      rw [hint_eq m i]
      set μi := ∫ ω', X m i ω' ∂(P m)
      have hset_eq : ({ω | M < |X' m i ω - μi|} : Set (Ω m)) =ᵐ[P m]
          {ω | M < |X m i ω - μi|} := by
        rw [ae_eq_set]
        have hzero : P m {ω | X m i ω ≠ X' m i ω} = 0 := ae_iff.mp (hX_eq m i)
        have h1 : {ω | M < |X' m i ω - μi|} \ {ω | M < |X m i ω - μi|} ⊆
            {ω | X m i ω ≠ X' m i ω} := fun ω hω heq ↦
          hω.2 (show M < |X m i ω - μi| by rw [heq]; exact hω.1)
        have h2 : {ω | M < |X m i ω - μi|} \ {ω | M < |X' m i ω - μi|} ⊆
            {ω | X m i ω ≠ X' m i ω} := fun ω hω heq ↦
          hω.2 (show M < |X' m i ω - μi| by rw [← heq]; exact hω.1)
        exact ⟨measure_mono_null h1 hzero, measure_mono_null h2 hzero⟩
      rw [setIntegral_congr_set hset_eq]
      exact integral_congr_ae ((ae_restrict_of_ae (hX_eq m i)).mono fun ω heq ↦ by simp only [heq])
    simpa [hterm_eq] using hUI_m m hm
  have hres := asymp_indep_array_measurable hτ hμ hX'_meas hX'_pos hX'_indep hX'_L2
    hmean' hvar' hneg_mom' hsq_bdd' hUI'
  have hest_eq : ∀ m, tGRAEstimatorStar m τ (X' m) =ᵐ[P m] tGRAEstimatorStar m τ (X m) := by
    intro m
    filter_upwards [ae_all_iff.mpr (hX_eq m)] with ω hω
    exact tGRAEstimatorStar_congr fun i ↦ (hω i).symm
  refine ⟨hres.1.congr fun m ↦ integral_congr_ae (hest_eq m),
    hres.2.1.congr fun m ↦ by rw [variance_congr (hest_eq m)],
    hres.2.2.congr fun m ↦ by simp only [integral_congr_ae (hest_eq m), hint_eq]⟩

end Papers.arxiv_2208_10578
