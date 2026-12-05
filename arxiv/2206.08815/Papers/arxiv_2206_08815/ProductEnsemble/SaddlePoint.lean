module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2206_08815.ProductEnsemble.SaddleDeriv

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Recursive Saddle-Point Asymptotics for Product Ginibre Kernels

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the second-
derivative asymptotic step and the joint inductive proof (`ABEv2.tex`, unnumbered large-$N$
potential asymptotic, Section 1.3, lines 608–613, and first/second derivative rates) of the
logarithmic potential `prodLog m u = -log (prodPhi m u)` for all $m \ge 1$.

## Main declarations

- `Papers.arxiv_2206_08815.prodLog_tendsto_const`
- `Papers.arxiv_2206_08815.deriv_prodLog_sub_exp_isBigO`
- `Papers.arxiv_2206_08815.deriv2_prodLog_ratio_tendsto`

## Source correspondence

- `ABEv2.tex`, Section 1.3 (`\eqref{Q products}`, lines 608–615)
  and Definition 1.1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2206_08815

private lemma deriv2_prodLog_succ_ratio_step {m : ℕ} (hm : 1 ≤ m)
    (ih₁ : Tendsto (fun u : ℝ ↦ prodLog m u - (m : ℝ) * Real.exp (u / (m : ℝ)) -
      ((m : ℝ) - 1) / (2 * (m : ℝ)) * u) atTop (𝓝 (prodLogAsympConst m)))
    (hI_lim : Tendsto (fun u : ℝ ↦
      Real.exp (((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) +
        (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u) * prodPhi (m + 1) u)
      atTop (𝓝 (Real.exp (-prodLogAsympConst m) *
        Real.sqrt (2 * Real.pi * (m : ℝ) / ((m + 1 : ℕ) : ℝ)))))
    (hGoal2 : (fun u : ℝ ↦ deriv (prodLog (m + 1)) u - Real.exp (u / ((m + 1 : ℕ) : ℝ)))
      =O[atTop] fun _ ↦ (1 : ℝ)) :
    Tendsto (fun u : ℝ ↦ deriv (deriv (prodLog (m + 1))) u /
      (1 / ((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)))) atTop (𝓝 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨V₀, hV₀⟩ := eventually_atTop.mp (ih₁.eventually
    (Metric.closedBall_mem_nhds (prodLogAsympConst m) zero_lt_one))
  have hV0_err : ∀ v ≥ V₀, |prodLog m v - (m : ℝ) * Real.exp (v / (m : ℝ)) -
      ((m : ℝ) - 1) / (2 * (m : ℝ)) * v - prodLogAsympConst m| ≤ 1 := fun v hv ↦ by
    have h := hV₀ v hv
    rwa [Real.dist_eq] at h
  obtain ⟨hcd_m, ⟨C₀, _, hbd₀⟩, _⟩ := prodPhi_contDiff_and_bounds hm
  let R : ℝ → ℝ := fun u ↦ Real.exp (u / ((m + 1 : ℕ) : ℝ))
  let r : ℝ → ℝ := fun u ↦ Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))
  let v₀ : ℝ → ℝ := fun u ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ) * u
  let scale : ℝ → ℝ := fun u ↦
    Real.exp (((m + 1 : ℕ) : ℝ) * R u + (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) * u)
  let I_fun : ℝ → ℝ := fun u ↦ scale u * prodPhi (m + 1) u
  let L_const : ℝ := Real.exp (-prodLogAsympConst m) *
    Real.sqrt (2 * Real.pi * (m : ℝ) / ((m + 1 : ℕ) : ℝ))
  have hL_pos : 0 < L_const := by positivity
  let p : ℝ → ℝ → ℝ := fun u v ↦ prodPhi m v * Real.exp (-Real.exp (u - v)) / prodPhi (m + 1) u
  have hinv_Z : ∀ᶠ u in atTop, (prodPhi (m + 1) u)⁻¹ ≤ (2 / L_const) * scale u := by
    have hI_half : ∀ᶠ u in atTop, L_const / 2 ≤ I_fun u :=
      hI_lim.eventually (eventually_ge_nhds (by linarith : L_const / 2 < L_const))
    refine hI_half.mono fun u hu ↦ ?_
    have h1 : prodPhi (m + 1) u = I_fun u / scale u := by
      dsimp [I_fun]; rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    rw [h1, inv_div]
    exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hu).trans_eq (by ring)
  have hv_tend : ∀ s : ℝ, Tendsto (fun u : ℝ ↦ v₀ u + s / r u) atTop atTop := fun s ↦ by
    have hr_tend : Tendsto (fun u ↦ s / r u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by positivity)))
    exact (tendsto_id.const_mul_atTop (by positivity : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ))).atTop_add
      hr_tend
  have hR_top : Tendsto R atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hm1_pos)
  have hinvR : Tendsto (fun u ↦ (R u)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR_top
  have hE_sub : Tendsto (fun u ↦ (deriv (prodLog (m + 1)) u - R u) / R u) atTop (𝓝 0) :=
    ((isLittleO_one_iff ℝ).mp ((hGoal2.mul_isLittleO
      ((isLittleO_one_iff ℝ).mpr hinvR)).congr_right fun _ ↦ one_mul 1)).congr
      fun u ↦ (div_eq_mul_inv _ _).symm
  have hE_div : Tendsto (fun u ↦ deriv (prodLog (m + 1)) u / R u) atTop (𝓝 1) := by
    simpa using (hE_sub.add_const 1).congr (fun u ↦ by
      have hR_ne : R u ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hR_ne]; ring)
  have hER_sq : Tendsto (fun u ↦ (deriv (prodLog (m + 1)) u - R u) ^ 2 / R u) atTop (𝓝 0) := by
    have ho : (fun u ↦ (deriv (prodLog (m + 1)) u - R u) ^ 2 / R u) =o[atTop] fun _ ↦ (1 : ℝ) :=
      ((hGoal2.pow 2).mul_isLittleO ((isLittleO_one_iff ℝ).mpr hinvR)).congr'
        (Eventually.of_forall fun u ↦ (div_eq_mul_inv _ _).symm)
        (Eventually.of_forall fun _ ↦ by norm_num)
    exact (isLittleO_one_iff ℝ).mp ho
  have hV_lim : Tendsto (fun u ↦ ∫ v, ((Real.exp (u - v) - R u) ^ 2 / R u) * p u v)
      atTop (𝓝 ((m : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
    have hint_V : ∀ u, Integrable (fun v ↦ ((Real.exp (u - v) - R u) ^ 2 / R u) * p u v) :=
      fun u ↦ by
        have hsucc := deriv2_prodLog_succ_eq_sub_exp hm u
        refine (((hsucc.2.2.2.1.const_mul (R u)⁻¹).sub
          (hsucc.2.2.1.const_mul 2)).add (hsucc.1.const_mul (R u))).congr
          (Eventually.of_forall fun v ↦ ?_)
        dsimp only [p, Pi.sub_apply, Pi.add_apply]
        have hR_ne : R u ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hR_ne]; ring
    let V_L : ℝ → ℝ := fun u ↦
      ∫ v in Iic V₀, ((Real.exp (u - v) - R u) ^ 2 / R u) * p u v
    let V_R : ℝ → ℝ := fun u ↦
      ∫ v in Ioi V₀, ((Real.exp (u - v) - R u) ^ 2 / R u) * p u v
    have hVL_0 : Tendsto V_L atTop (𝓝 0) := by
      have ht0 : Tendsto (fun u ↦ (2 / L_const * (2 * C₀)) *
          ((scale u * ∫ v in Iic V₀, Real.exp (-v / 2) * Real.exp (u - v) ^ 2 *
            Real.exp (-Real.exp (u - v))) +
          (R u * scale u * ∫ v in Iic V₀, Real.exp (-v / 2) * Real.exp (u - v) ^ 0 *
            Real.exp (-Real.exp (u - v))))) atTop (𝓝 0) := by
        have t02 := tendsto_Iic_tail_zero hm V₀ 0 2
        have t10 := tendsto_Iic_tail_zero hm V₀ 1 0
        have ht_sum := t02.add t10
        rw [add_zero] at ht_sum
        have htm := ht_sum.const_mul (2 / L_const * (2 * C₀))
        rw [mul_zero] at htm
        exact htm.congr (fun u ↦ by
          dsimp only [R, scale]
          simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, Nat.cast_one])
      refine squeeze_zero' (Eventually.of_forall fun u ↦ setIntegral_nonneg measurableSet_Iic
        fun v _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (Real.exp_pos _).le) (div_nonneg
          (mul_nonneg (prodPhi_pos hm v).le (Real.exp_pos _).le)
          (prodPhi_pos (by omega) u).le)) ?_ ht0
      filter_upwards [eventually_ge_atTop (0 : ℝ), hinv_Z] with u hu0 huZ
      have hR1 : (R u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
        (Real.one_le_exp (div_nonneg hu0 hm1_pos.le))
      have hi2 := (integrable_exp_neg_half_mul_pow_ker u 2).integrableOn (s := Iic V₀)
      have hi0 := (integrable_exp_neg_half_mul_pow_ker u 0).integrableOn (s := Iic V₀)
      have hi21 : IntegrableOn (fun v ↦ scale u *
          (Real.exp (-v / 2) * Real.exp (u - v) ^ 2 * Real.exp (-Real.exp (u - v))))
          (Iic V₀) := hi2.const_mul _
      have hi01 : IntegrableOn (fun v ↦ R u * scale u *
          (Real.exp (-v / 2) * Real.exp (u - v) ^ 0 * Real.exp (-Real.exp (u - v))))
          (Iic V₀) := hi0.const_mul _
      dsimp [V_L]
      rw [← integral_const_mul (scale u), ← integral_const_mul (R u * scale u),
        ← integral_add hi21 hi01, ← integral_const_mul]
      refine setIntegral_mono_on (hint_V u).integrableOn
        ((hi21.add hi01).const_mul _) measurableSet_Iic fun v _ ↦ ?_
      have hZ := prodPhi_pos (by omega : 1 ≤ m + 1) u
      have hp_nn : 0 ≤ p u v := div_nonneg (mul_nonneg (prodPhi_pos hm v).le
        (Real.exp_pos _).le) hZ.le
      have hsq : (Real.exp (u - v) - R u) ^ 2 / R u ≤ 2 * Real.exp (u - v) ^ 2 + 2 * R u := by
        have h1 : (Real.exp (u - v) - R u) ^ 2 ≤ 2 * Real.exp (u - v) ^ 2 + 2 * R u ^ 2 := by
          nlinarith [sq_nonneg (Real.exp (u - v) + R u)]
        have h2 : (Real.exp (u - v) - R u) ^ 2 / R u ≤
            (R u)⁻¹ * (2 * Real.exp (u - v) ^ 2) + 2 * R u := by
          rw [div_le_iff₀ (Real.exp_pos _)]
          have hcan : R u * ((R u)⁻¹ * (2 * Real.exp (u - v) ^ 2) + 2 * R u) =
              2 * Real.exp (u - v) ^ 2 + 2 * R u ^ 2 := by
            dsimp [R]; field_simp [(Real.exp_pos _).ne']
          linarith
        linarith [mul_le_of_le_one_left (by positivity : 0 ≤ 2 * Real.exp (u - v) ^ 2) hR1]
      have hp_bd : p u v ≤ 2 / L_const * C₀ * scale u * Real.exp (-v / 2) *
          Real.exp (-Real.exp (u - v)) := by
        dsimp [p]; rw [div_eq_mul_inv]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbd₀ v))
          (Real.exp_pos _).le) huZ (inv_pos.mpr hZ).le (by positivity)).trans_eq (by ring)
      refine (mul_le_mul hsq hp_bd hp_nn (by positivity)).trans_eq ?_
      simp only [pow_zero, mul_one]; ring
    let a_g : ℝ := ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ))
    have ha_g : 0 < a_g := by positivity
    let H : ℝ → ℝ → ℝ := fun u s ↦ if V₀ < v₀ u + s / r u then
      Real.exp (-(prodLog m (v₀ u + s / r u) - (m : ℝ) * Real.exp
        ((v₀ u + s / r u) / (m : ℝ)) - ((m : ℝ) - 1) / (2 * (m : ℝ)) * (v₀ u + s / r u))) *
      (R u * (Real.exp (-(s / r u)) - 1) ^ 2) *
      Real.exp (-R u * prodSaddleF m (s / r u) - ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r u))
      else 0
    have hVR_eq : ∀ u, V_R u = (I_fun u)⁻¹ * ∫ s : ℝ, H u s := fun u ↦ by
      dsimp only [V_R]
      rw [integral_Ioi_change_var _ V₀ (v₀ u)
        (Real.exp_pos (u / (2 * ((m + 1 : ℕ) : ℝ)))), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only [H, r]
      by_cases hs : V₀ < v₀ u + s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))
      · simp only [hs, ↓reduceIte]
        have hIeq : (I_fun u)⁻¹ = (prodPhi (m + 1) u)⁻¹ * (scale u)⁻¹ := by
          dsimp [I_fun]; rw [mul_inv, mul_comm]
        have huv : u - (v₀ u + s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))) =
            u / ((m + 1 : ℕ) : ℝ) - s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))) := by
          dsimp [v₀]; push_cast; field_simp [hm1_pos.ne']; ring
        have heuv : (Real.exp (u - (v₀ u + s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))))) -
              R u) ^ 2 / R u =
            R u * (Real.exp (-(s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))))) - 1) ^ 2 := by
          rw [huv, show u / ((m + 1 : ℕ) : ℝ) - s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))) =
            u / ((m + 1 : ℕ) : ℝ) + -(s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))) by ring,
            Real.exp_add]
          dsimp [R]; rw [show (Real.exp (u / ((m + 1 : ℕ) : ℝ)) *
            Real.exp (-(s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))))) -
            Real.exp (u / ((m + 1 : ℕ) : ℝ))) ^ 2 = Real.exp (u / ((m + 1 : ℕ) : ℝ)) ^ 2 *
            (Real.exp (-(s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))))) - 1) ^ 2 by ring]
          field_simp [(Real.exp_pos _).ne']
        have hsc := prodPhi_mul_scale_eq hm u s
        have hcan : (scale u)⁻¹ * scale u = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
        dsimp only [p, R, r, v₀] at hsc ⊢
        rw [heuv]
        calc (Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))))⁻¹ *
              (Real.exp (u / ((m + 1 : ℕ) : ℝ)) *
                (Real.exp (-(s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))))) - 1) ^ 2 *
                (prodPhi m ((m : ℝ) / ((m + 1 : ℕ) : ℝ) * u +
                    s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))) *
                  Real.exp (-Real.exp (u -
                    ((m : ℝ) / ((m + 1 : ℕ) : ℝ) * u +
                      s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))))) /
                  prodPhi (m + 1) u))
            = (prodPhi (m + 1) u)⁻¹ * (Real.exp (u / ((m + 1 : ℕ) : ℝ)) *
                (Real.exp (-(s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))))) - 1) ^ 2) *
                ((scale u)⁻¹ * (scale u *
                  ((Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))))⁻¹ *
                    (prodPhi m ((m : ℝ) / ((m + 1 : ℕ) : ℝ) * u +
                        s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))) *
                      Real.exp (-Real.exp (u -
                        ((m : ℝ) / ((m + 1 : ℕ) : ℝ) * u +
                          s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))))))))) := by
                rw [← mul_assoc (scale u)⁻¹, hcan, one_mul, div_eq_mul_inv]; ring
          _ = _ := by rw [hsc, hIeq]; ring
      · simp only [hs, ↓reduceIte, mul_zero]
    set Cm : ℝ := max (2 : ℝ) (4 * (m : ℝ) * ((m + 1 : ℕ) : ℝ))
    have hH_lim : Tendsto (fun u ↦ ∫ s : ℝ, H u s) atTop
        (𝓝 (∫ s : ℝ, Real.exp (-prodLogAsympConst m) * s ^ 2 * Real.exp (-a_g * s ^ 2))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun s ↦ Real.exp (-prodLogAsympConst m + 1) * (Real.exp 2 * s ^ 2 + 8 * Cm ^ 2) *
          Real.exp (1 / 2) * Real.exp (-s ^ 2 / (8 * (m : ℝ)))) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun u ↦ ?_
        have hmeas : MeasurableSet {s : ℝ | V₀ < v₀ u + s / r u} :=
          measurableSet_lt measurable_const (by fun_prop)
        have hcd_L : Continuous (prodLog m) := (prodLog_contDiff hm).continuous
        have hc1 : Continuous (fun s : ℝ ↦ Real.exp (-(prodLog m (v₀ u + s / r u) -
            (m : ℝ) * Real.exp ((v₀ u + s / r u) / (m : ℝ)) -
            ((m : ℝ) - 1) / (2 * (m : ℝ)) * (v₀ u + s / r u)))) := by fun_prop
        have hc2 : Continuous (fun s : ℝ ↦ R u * (Real.exp (-(s / r u)) - 1) ^ 2) := by fun_prop
        have hc3 : Continuous (fun s : ℝ ↦ Real.exp (-R u * prodSaddleF m (s / r u) -
            ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r u))) := by
          simp only [prodSaddleF_def]; fun_prop
        exact ((hc1.mul hc2).mul hc3).aestronglyMeasurable.indicator hmeas |>.congr
          (Eventually.of_forall fun s ↦ by by_cases hs : V₀ < v₀ u + s / r u <;> simp [H, hs])
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        filter_upwards with s
        rw [Real.norm_eq_abs]
        by_cases hs : V₀ < v₀ u + s / r u
        · dsimp only [H]; simp only [hs, ↓reduceIte]
          rw [abs_of_nonneg (by positivity)]
          have herr := Real.exp_le_exp.mpr
            (show -(prodLog m (v₀ u + s / r u) - (m : ℝ) * Real.exp ((v₀ u + s / r u) /
              (m : ℝ)) - ((m : ℝ) - 1) / (2 * (m : ℝ)) * (v₀ u + s / r u)) ≤
              -prodLogAsympConst m + 1 by linarith [(abs_le.mp (hV0_err _ hs.le)).1])
          have hsplit : Real.exp (-R u * prodSaddleF m (s / r u) -
              ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r u)) =
              Real.exp (-(1 / 2) * R u * prodSaddleF m (s / r u)) *
              Real.exp (-(1 / 2) * R u * prodSaddleF m (s / r u) -
                ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r u)) := by
            rw [← Real.exp_add]; congr 1; ring
          have hs1 := saddle_exp_mul_sub_one_sq_le hm hu (s := s)
          have hs2 := (exp_neg_saddle_mul_le hm hu (s := s)).2
          rw [hsplit, ← mul_assoc]
          have hm1 := mul_le_mul herr hs1 (by positivity) (by positivity)
          rw [← mul_assoc] at hm1
          refine (mul_le_mul hm1 hs2 (Real.exp_pos _).le (by positivity)).trans_eq ?_
          dsimp only [Cm]; ring
        · simp only [H, hs, ↓reduceIte, abs_zero]; positivity
      · have hi1 := (integrable_sq_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * (m : ℝ))))
          |>.const_mul (Real.exp (-prodLogAsympConst m + 1) * Real.exp 2 * Real.exp (1 / 2))
        have hi2 := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * (m : ℝ))))
          |>.const_mul (Real.exp (-prodLogAsympConst m + 1) * (8 * Cm ^ 2) * Real.exp (1 / 2))
        refine (hi1.add hi2).congr (Eventually.of_forall fun s ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [show -(1 / (8 * (m : ℝ))) * s ^ 2 = -s ^ 2 / (8 * (m : ℝ)) by ring]; ring
      · filter_upwards with s
        have h1 : Tendsto (fun u ↦ Real.exp (-(prodLog m (v₀ u + s / r u) -
            (m : ℝ) * Real.exp ((v₀ u + s / r u) / (m : ℝ)) -
            ((m : ℝ) - 1) / (2 * (m : ℝ)) * (v₀ u + s / r u)))) atTop
            (𝓝 (Real.exp (-prodLogAsympConst m))) :=
          Real.continuous_exp.continuousAt.tendsto.comp (ih₁.comp (hv_tend s)).neg
        have h2 := tendsto_exp_neg_sub_one_sq hm s
        have h3 : Tendsto (fun u ↦ Real.exp (-R u * prodSaddleF m (s / r u) -
            ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r u))) atTop (𝓝 (Real.exp (-a_g * s ^ 2))) := by
          have hys : Tendsto (fun u ↦ s / r u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
            (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by positivity)))
          have hlin_lim := (hys.const_mul (((m : ℝ) - 1) / (2 * (m : ℝ)))).trans_eq
            (congrArg 𝓝 (mul_zero _))
          have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp
            ((tendsto_saddleF_mul_exp hm s).neg.sub hlin_lim)
          rw [sub_zero, show -(((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) * s ^ 2) = -a_g * s ^ 2 by
            dsimp [a_g]; ring] at hexp_lim
          exact hexp_lim.congr (fun u ↦ congrArg Real.exp (by dsimp only [R, r]; ring))
        refine ((h1.mul h2).mul h3).congr' ?_
        filter_upwards [(hv_tend s).eventually (eventually_gt_atTop V₀)] with u hu
        dsimp only [H]; simp only [hu, ↓reduceIte]; dsimp only [R, r]
    have hH_val : ∫ s : ℝ, Real.exp (-prodLogAsympConst m) * s ^ 2 * Real.exp (-a_g * s ^ 2) =
        L_const * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      rw [show (fun s : ℝ ↦ Real.exp (-prodLogAsympConst m) * s ^ 2 * Real.exp (-a_g * s ^ 2)) =
        fun s ↦ Real.exp (-prodLogAsympConst m) * (s ^ 2 * Real.exp (-a_g * s ^ 2)) from
        funext fun _ ↦ by ring, integral_const_mul, integral_sq_mul_exp_neg_mul_sq ha_g]
      dsimp [L_const, a_g]
      rw [show Real.pi / (((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ))) =
        2 * Real.pi * (m : ℝ) / ((m + 1 : ℕ) : ℝ) by field_simp [hm_pos.ne', hm1_pos.ne']]
      field_simp [hm_pos.ne', hm1_pos.ne']
    have hVR_lim : Tendsto V_R atTop (𝓝 ((m : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
      rw [hH_val] at hH_lim
      have hlim := (hI_lim.inv₀ hL_pos.ne').mul hH_lim
      rw [show L_const⁻¹ * (L_const * ((m : ℝ) / ((m + 1 : ℕ) : ℝ))) =
        (m : ℝ) / ((m + 1 : ℕ) : ℝ) by field_simp [hL_pos.ne']] at hlim
      exact hlim.congr (fun u ↦ (hVR_eq u).symm)
    have hV_split : ∀ u, ∫ v, ((Real.exp (u - v) - R u) ^ 2 / R u) * p u v =
        V_L u + V_R u := fun u ↦ by
      dsimp [V_L, V_R]
      rw [← integral_add_compl (s := Iic V₀) measurableSet_Iic (hint_V u), compl_Iic]
    simpa [hV_split] using hVL_0.add hVR_lim
  have hratio_eq : ∀ u, deriv (deriv (prodLog (m + 1))) u / (1 / ((m + 1 : ℕ) : ℝ) * R u) =
      ((m + 1 : ℕ) : ℝ) * (deriv (prodLog (m + 1)) u / R u -
        (∫ v, ((Real.exp (u - v) - R u) ^ 2 / R u) * p u v) +
        (deriv (prodLog (m + 1)) u - R u) ^ 2 / R u) := fun u ↦ by
    have hsucc := deriv2_prodLog_succ_eq_sub_exp hm u
    set E := deriv (prodLog (m + 1)) u
    have hvar : ∫ v, (Real.exp (u - v) - E) ^ 2 * p u v =
        (∫ v, (Real.exp (u - v) - R u) ^ 2 * p u v) - (E - R u) ^ 2 := by
      have hp_int : Integrable (p u) := hsucc.1
      have hp_one : ∫ v, p u v = 1 := hsucc.2.1
      have hi_psiR : Integrable (fun v ↦ (Real.exp (u - v) - R u) ^ 2 * p u v) :=
        ((hsucc.2.2.2.1.sub (hsucc.2.2.1.const_mul (2 * R u))).add
          (hp_int.const_mul (R u ^ 2))).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)
      have hi_lin : Integrable (fun v ↦ (2 * (E - R u)) * ((Real.exp (u - v) - R u) * p u v)) :=
        ((hsucc.2.2.1.sub (hp_int.const_mul (R u))).const_mul (2 * (E - R u))).congr
          (Eventually.of_forall fun _ ↦ by dsimp; ring)
      have hi_sub : Integrable (fun v ↦ (Real.exp (u - v) - R u) ^ 2 * p u v -
          (2 * (E - R u)) * ((Real.exp (u - v) - R u) * p u v)) := hi_psiR.sub hi_lin
      have hl : ∫ v, (2 * (E - R u)) * ((Real.exp (u - v) - R u) * p u v) =
          2 * (E - R u) ^ 2 := by
        rw [integral_const_mul, show (fun v ↦ (Real.exp (u - v) - R u) * p u v) =
          fun v ↦ Real.exp (u - v) * p u v - R u * p u v from funext fun _ ↦ by ring,
          integral_sub hsucc.2.2.1 (hp_int.const_mul (R u)), integral_const_mul, hp_one,
          ← hsucc.2.2.2.2.1]
        ring
      calc ∫ v, (Real.exp (u - v) - E) ^ 2 * p u v
          = ∫ v, (((Real.exp (u - v) - R u) ^ 2 * p u v -
              (2 * (E - R u)) * ((Real.exp (u - v) - R u) * p u v)) +
              (E - R u) ^ 2 * p u v) :=
            integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
        _ = ((∫ v, (Real.exp (u - v) - R u) ^ 2 * p u v) -
              ∫ v, (2 * (E - R u)) * ((Real.exp (u - v) - R u) * p u v)) +
              ∫ v, (E - R u) ^ 2 * p u v := by
            rw [integral_add hi_sub (hp_int.const_mul _), integral_sub hi_psiR hi_lin]
        _ = ((∫ v, (Real.exp (u - v) - R u) ^ 2 * p u v) - 2 * (E - R u) ^ 2) +
              (E - R u) ^ 2 := by
            rw [hl, integral_const_mul, hp_one, mul_one]
        _ = (∫ v, (Real.exp (u - v) - R u) ^ 2 * p u v) - (E - R u) ^ 2 := by ring
    have hdd : deriv (deriv (prodLog (m + 1))) u =
        E - ∫ v, (Real.exp (u - v) - E) ^ 2 * p u v := by
      have h := hsucc.2.2.2.2.2
      dsimp only at h
      rwa [← hsucc.2.2.2.2.1] at h
    rw [hdd, hvar]
    have hdiv_int : ∫ v, ((Real.exp (u - v) - R u) ^ 2 / R u) * p u v =
        (∫ v, (Real.exp (u - v) - R u) ^ 2 * p u v) / R u := by
      rw [← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hR_ne : R u ≠ 0 := (Real.exp_pos _).ne'
    rw [hdiv_int]; field_simp [hm1_pos.ne', hR_ne]; ring
  have hlim_all := ((hE_div.sub hV_lim).add hER_sq).const_mul ((m + 1 : ℕ) : ℝ)
  rw [show ((m + 1 : ℕ) : ℝ) * (1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) + 0) = 1 by
    field_simp [hm1_pos.ne']; push_cast; ring] at hlim_all
  exact hlim_all.congr (fun u ↦ (hratio_eq u).symm)

private lemma prodLog_asymp_all : ∀ {m : ℕ}, 1 ≤ m →
    Tendsto (fun u : ℝ ↦ prodLog m u - (m : ℝ) * Real.exp (u / (m : ℝ)) -
      ((m : ℝ) - 1) / (2 * (m : ℝ)) * u) atTop (𝓝 (prodLogAsympConst m)) ∧
    ((fun u : ℝ ↦ deriv (prodLog m) u - Real.exp (u / (m : ℝ))) =O[atTop] fun _ ↦ (1 : ℝ)) ∧
    Tendsto (fun u : ℝ ↦ deriv (deriv (prodLog m)) u / (1 / (m : ℝ) * Real.exp (u / (m : ℝ))))
      atTop (𝓝 1) := by
  intro m hm; induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨tendsto_const_nhds.congr (fun u ↦ by simp [prodLog_one, prodLogAsympConst_one]),
      (isBigO_zero _ _).congr_left (fun u ↦ by
        rw [show deriv (prodLog 1) = Real.exp from by
          ext x; rw [show prodLog 1 = Real.exp from funext prodLog_one, Real.deriv_exp]]; simp),
      tendsto_const_nhds.congr (fun u ↦ by
        rw [show deriv (prodLog 1) = Real.exp from by
          ext x; rw [show prodLog 1 = Real.exp from funext prodLog_one, Real.deriv_exp],
          Real.deriv_exp]; simp [(Real.exp_pos u).ne'])⟩
  | succ m hm ih =>
    rcases ih with ⟨ih₁, ih₂, _⟩
    have ⟨hI_lim, hGoal1⟩ := prodLog_succ_limit_step hm ih₁
    have hGoal2 := deriv_prodLog_succ_isBigO_step hm ih₁ ih₂ hI_lim
    have hGoal3 := deriv2_prodLog_succ_ratio_step hm ih₁ hI_lim hGoal2
    exact ⟨hGoal1, hGoal2, hGoal3⟩

/-- Asymptotic expansion (`ABEv2.tex`, unnumbered large-$N$ potential asymptotic, Section 1.3,
lines 608–613) of `prodLog m u` for $m \ge 1$:
`prodLog m u - m * exp (u / m) - ((m - 1) / (2 * m)) * u → prodLogAsympConst m` as
$u \to \infty$. -/
theorem prodLog_tendsto_const {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun u : ℝ ↦ prodLog m u - (m : ℝ) * Real.exp (u / (m : ℝ)) -
      ((m : ℝ) - 1) / (2 * (m : ℝ)) * u) atTop (𝓝 (prodLogAsympConst m)) :=
  (prodLog_asymp_all hm).1

/-- Bounded first-derivative error `deriv (prodLog m) u - exp (u / m) = O(1)` as $u \to \infty$
for every $m \ge 1$. -/
theorem deriv_prodLog_sub_exp_isBigO {m : ℕ} (hm : 1 ≤ m) :
    (fun u : ℝ ↦ deriv (prodLog m) u - Real.exp (u / (m : ℝ))) =O[atTop] fun _ ↦ (1 : ℝ) :=
  (prodLog_asymp_all hm).2.1

/-- Second-derivative asymptotic ratio `deriv (deriv (prodLog m)) u / (1 / m * exp (u / m)) → 1`
as $u \to \infty$ for every $m \ge 1$. -/
theorem deriv2_prodLog_ratio_tendsto {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun u : ℝ ↦ deriv (deriv (prodLog m)) u / (1 / (m : ℝ) * Real.exp (u / (m : ℝ))))
      atTop (𝓝 1) :=
  (prodLog_asymp_all hm).2.2

end Papers.arxiv_2206_08815
