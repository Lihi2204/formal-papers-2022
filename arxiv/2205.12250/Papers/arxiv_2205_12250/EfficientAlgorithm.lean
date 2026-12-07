module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12250.RoughLowerBoundThm
public import Papers.arxiv_2205_12250.SlaterDiscretization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Deterministic Polynomial-Time Slater Algorithm (`thm:efficient_multiplicative_error`)

Formalizes the adaptive infrared cutoff `slaterAdaptiveCutoff`, the Slater determinant and
operation count complexity metrics `slaterDetCount` and `slaterEvalOpsCount`, the general
second-moment reduction `condExp_sum_mul_rhoNormSq`, the arbitrary-bias inverse-polynomial
approximation error bound `slaterSumNN_arbitrary_bias_error`, Theorem 3
(`thm:efficient_multiplicative_error`), its rough-activation corollary, and a concrete ReLU
non-vacuity witness in Lean with standard axioms.

## Main declarations

* Adaptive cutoff and complexity metrics: `slaterAdaptiveCutoff`, `slaterAdaptiveCutoff_def`,
  `one_le_slaterAdaptiveCutoff`, `slaterAdaptiveCutoff_pos`, `slaterDetCount`,
  `slaterDetCount_def`, `slaterEvalOpsCount`, `slaterEvalOpsCount_def`, `card_slaterTerms`.
* Conditional expectation reduction: `condExp_sum_mul_rhoNormSq`.
* Arbitrary-bias inverse-polynomial error bound: `slaterSumNN_arbitrary_bias_error`.
* Main multiplicative-error algorithm theorems: `efficient_multiplicative_error`,
  `efficient_multiplicative_error_of_isRough`.
* Non-vacuity witness: `exists_efficient_multiplicative_error_nonvacuous`.

## Source correspondence

* Section 4 (`thm:efficient_multiplicative_error`, `main_jml.tex:505-510`) and Section 9
  (`lem:truncerror`, `lem:discerror`, `cor:Dgradbound`, `main_jml.tex:1157-1160`) of
  `arXiv:2205.12250v2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BigOperators

/-! ### 1. Adaptive Infrared Cutoff and Slater Complexity Counts -/
section AdaptiveCutoffAndCounts

/-- Adaptive infrared cutoff `t_w = max((2 √d ‖w‖_∞)⁻¹, 1)` for a single-neuron weight
vector `w : Config n d`. -/
@[expose]
def slaterAdaptiveCutoff {n d : ℕ} (w : Config n d) : ℝ :=
  max ((2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹) 1

theorem slaterAdaptiveCutoff_def {n d : ℕ} (w : Config n d) :
    slaterAdaptiveCutoff w = max ((2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹) 1 := rfl

@[simp]
theorem one_le_slaterAdaptiveCutoff {n d : ℕ} (w : Config n d) :
    1 ≤ slaterAdaptiveCutoff w :=
  le_max_right _ _

/-- Positivity of `slaterAdaptiveCutoff w`. -/
theorem slaterAdaptiveCutoff_pos {n d : ℕ} (w : Config n d) :
    0 < slaterAdaptiveCutoff w :=
  zero_lt_one.trans_le (one_le_slaterAdaptiveCutoff w)

/-- Number of `n × n` Slater determinants `2 m N` evaluated by `slaterSumNN`. -/
@[expose]
def slaterDetCount (m N : ℕ) : ℕ :=
  2 * m * N

/-- Operation count `2 m N n³` for evaluating `2 m N` Slater determinants of size `n × n` at
`O(n³)` operations per determinant. -/
@[expose]
def slaterEvalOpsCount (m n N : ℕ) : ℕ :=
  2 * m * N * n ^ 3

theorem slaterDetCount_def (m N : ℕ) :
    slaterDetCount m N = 2 * m * N := rfl

theorem slaterEvalOpsCount_def (m n N : ℕ) :
    slaterEvalOpsCount m n N = 2 * m * N * n ^ 3 := rfl

/-- Exact correspondence between `slaterDetCount m N` and the number of Slater determinant
terms `(k, (s, p))` summed in `slaterSumNN`. -/
theorem card_slaterTerms (m N : ℕ) :
    Fintype.card (Fin m × (Bool × Fin N)) = slaterDetCount m N := by
  rw [slaterDetCount_def, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin]
  ring

private lemma inv_two_sqrt_mul_configSupNorm_le {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {C ctilde : ℝ} (hct : 0 < ctilde) {w : Config n d}
    (hw : IsTypicalSingleWeight C ctilde w) :
    (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹ ≤ Real.sqrt ((n : ℝ) / (2 * ctilde)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have hnorm_le := configNormSq_le_mul_configSupNorm_sq w
  have hw_lo : ctilde / 2 ≤ configNormSq w := hw.1
  have hsup_nn : 0 ≤ configSupNorm w := configSupNorm_nonneg w
  have hsup_sq_pos : 0 < (n * d : ℝ) * (configSupNorm w) ^ 2 := by linarith
  have hsup_pos : 0 < configSupNorm w := by
    by_contra hle
    push Not at hle
    have h0 : configSupNorm w = 0 := le_antisymm hle hsup_nn
    rw [h0, zero_pow two_ne_zero, mul_zero] at hsup_sq_pos
    exact lt_irrefl 0 hsup_sq_pos
  have hden_pos : 0 < 2 * Real.sqrt (d : ℝ) * configSupNorm w := by positivity
  have hsq_lb : (2 * ctilde) / (n : ℝ) ≤ (2 * Real.sqrt (d : ℝ) * configSupNorm w) ^ 2 := by
    have h1 : ctilde / 2 ≤ (n * d : ℝ) * (configSupNorm w) ^ 2 := hw_lo.trans hnorm_le
    have h2 : (2 * ctilde) / (n : ℝ) = (4 / (n : ℝ)) * (ctilde / 2) := by
      field_simp [hn_pos.ne']
      ring
    have h3 : (4 / (n : ℝ)) * ((n * d : ℝ) * (configSupNorm w) ^ 2) =
        (2 * Real.sqrt (d : ℝ) * configSupNorm w) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]
      field_simp [hn_pos.ne']
      ring
    rw [h2, ← h3]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsqrt_lb : Real.sqrt ((2 * ctilde) / (n : ℝ)) ≤
      2 * Real.sqrt (d : ℝ) * configSupNorm w := by
    calc Real.sqrt ((2 * ctilde) / (n : ℝ))
        ≤ Real.sqrt ((2 * Real.sqrt (d : ℝ) * configSupNorm w) ^ 2) := Real.sqrt_le_sqrt hsq_lb
      _ = 2 * Real.sqrt (d : ℝ) * configSupNorm w := Real.sqrt_sq hden_pos.le
  have hsqrt_pos : 0 < Real.sqrt ((2 * ctilde) / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  calc (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹
      ≤ (Real.sqrt ((2 * ctilde) / (n : ℝ)))⁻¹ := inv_anti₀ hsqrt_pos hsqrt_lb
    _ = Real.sqrt ((n : ℝ) / (2 * ctilde)) := by
        rw [← Real.sqrt_inv, inv_div]

end AdaptiveCutoffAndCounts

/-! ### 2. Conditional Expectation Identity for Weighted `L²` Sums -/
section CondExpIdentity

private lemma mul_eq_prod_coord_ite {m : ℕ} (k l : Fin m) (a : Fin m → ℝ) :
    a k * a l = ∏ i : Fin m, if i = k then (if i = l then a i ^ 2 else a i)
      else if i = l then a i else 1 := by
  by_cases hkl : k = l
  · subst hkl
    rw [show (fun i : Fin m ↦ if i = k then (if i = k then a i ^ 2 else a i)
        else if i = k then a i else 1) = fun i ↦ if i = k then a i ^ 2 else 1 from
      funext fun i ↦ by split_ifs <;> rfl,
      Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, sq]
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hkl h)),
      ← Finset.mul_prod_erase (Finset.univ.erase k) _
        (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hkl h.symm)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      Finset.prod_eq_one fun i hi ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((Finset.mem_erase.mp
              (Finset.mem_erase.mp hi).2).1 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim ((Finset.mem_erase.mp hi).1 h))],
      mul_one]

private lemma integrable_and_integral_xavierHeAMeasure_mul {m : ℕ} {ctilde : ℝ} (hct : 0 ≤ ctilde)
    (k l : Fin m) :
    Integrable (fun a : Fin m → ℝ ↦ a k * a l) (xavierHeAMeasure m ctilde) ∧
      ∫ a : Fin m → ℝ, a k * a l ∂(xavierHeAMeasure m ctilde) =
        if k = l then ctilde / (m : ℝ) else 0 := by
  rw [xavierHeAMeasure_eq_of_nonneg hct]
  set v : ℝ≥0 := ⟨ctilde / (m : ℝ), by positivity⟩
  set μ₀ : Measure ℝ := gaussianReal 0 v
  let f : Fin m → ℝ → ℝ := fun i x ↦
    if i = k then (if i = l then x ^ 2 else x) else if i = l then x else 1
  have hprod : (fun a : Fin m → ℝ ↦ a k * a l) = fun a ↦ ∏ i : Fin m, f i (a i) :=
    funext (mul_eq_prod_coord_ite k l)
  have hid : Integrable (fun x : ℝ ↦ x) μ₀ :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ₀ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal' 2 (by simp) (μ := 0) (v := v)).integrable_norm_rpow
        (by simp) (by simp)
  refine ⟨hprod ▸ Integrable.fintype_prod_dep (fun i ↦ by
    dsimp [f]; split_ifs <;> [exact hsq; exact hid; exact hid; exact integrable_const 1]), ?_⟩
  rw [hprod, integral_fintype_prod_eq_prod f]
  simp_rw [fun i : Fin m ↦ show ∫ x, f i x ∂μ₀ =
      if i = k then (if i = l then (v : ℝ) else 0) else if i = l then 0 else 1 by
    dsimp [f]; split_ifs
    · rw [TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
    all_goals simp [μ₀]]
  by_cases hkl : k = l
  · subst hkl
    rw [show (fun i : Fin m ↦ if i = k then (if i = k then (v : ℝ) else 0)
        else if i = k then 0 else 1) = fun i ↦ if i = k then (v : ℝ) else 1 from
      funext fun i ↦ by split_ifs <;> rfl]
    simp only [↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ]
    rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hkl h)]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp [hkl]

/-- Conditional expectation of the squared `L²(ρ_n)` norm of a linear combination
`x ↦ ∑ k, a_k g_k(x)` over centered independent outer-layer weights `a ~ 𝒩(0, (c̃/m) I_m)`. -/
theorem condExp_sum_mul_rhoNormSq {m n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (g : Fin m → Config n d → ℂ) (hg : ∀ k : Fin m, MemLp (g k) 2 (prodMeasure ρ))
    {ctilde : ℝ} (hct : 0 ≤ ctilde) :
    ∫ a : Fin m → ℝ, rhoNormSq ρ (fun x ↦ ∑ k : Fin m, (a k : ℂ) * g k x)
        ∂(xavierHeAMeasure m ctilde) =
      (ctilde / (m : ℝ)) * ∑ k : Fin m, rhoNormSq ρ (g k) := by
  have hint_inner : ∀ k l : Fin m,
      Integrable (fun x ↦ starRingEnd ℂ (g k x) * g l x) (prodMeasure ρ) := fun k l ↦
    (hg k).star.integrable_mul (hg l)
  have hexpand : ∀ a : Fin m → ℝ,
      rhoNormSq ρ (fun x ↦ ∑ k : Fin m, (a k : ℂ) * g k x) =
        ∑ k : Fin m, ∑ l : Fin m, (a k * a l) * (rhoInner ρ (g k) (g l)).re := fun a ↦ by
    have hinner :
        rhoInner ρ (fun x ↦ ∑ k : Fin m, (a k : ℂ) * g k x)
            (fun x ↦ ∑ k : Fin m, (a k : ℂ) * g k x) =
          ∑ k : Fin m, ∑ l : Fin m, ((a k * a l : ℝ) : ℂ) * rhoInner ρ (g k) (g l) := by
      rw [rhoInner_def, show (fun x : Config n d ↦
            starRingEnd ℂ (∑ k : Fin m, (a k : ℂ) * g k x) *
              (∑ l : Fin m, (a l : ℂ) * g l x)) =
          fun x ↦ ∑ k : Fin m, ∑ l : Fin m,
            ((a k * a l : ℝ) : ℂ) * (starRingEnd ℂ (g k x) * g l x) from by
        ext x
        simp only [map_sum, map_mul, Complex.conj_ofReal]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by push_cast; ring]
      rw [integral_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦ (hint_inner k l).const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_finsetSum _ fun l _ ↦ (hint_inner k l).const_mul _]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, rhoInner_def]
    have hre := congrArg Complex.re hinner
    rw [rhoInner_self_eq_ofReal_rhoNormSq, Complex.ofReal_re] at hre
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
  have hint_prod : ∀ k l : Fin m,
      Integrable (fun a : Fin m → ℝ ↦ (a k * a l) * (rhoInner ρ (g k) (g l)).re)
        (xavierHeAMeasure m ctilde) := fun k l ↦
    (integrable_and_integral_xavierHeAMeasure_mul hct k l).1.mul_const _
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_prod k l]
  calc
    ∑ k : Fin m, ∫ a : Fin m → ℝ,
        ∑ l : Fin m, (a k * a l) * (rhoInner ρ (g k) (g l)).re ∂(xavierHeAMeasure m ctilde)
      = ∑ k : Fin m, (ctilde / (m : ℝ)) * (rhoInner ρ (g k) (g k)).re := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_finsetSum _ fun l _ ↦ hint_prod k l]
          simp_rw [integral_mul_const, (integrable_and_integral_xavierHeAMeasure_mul hct k _).2,
            ite_mul, zero_mul, Finset.sum_ite_eq Finset.univ k (fun _ ↦ (ctilde / (m : ℝ)) * _),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ k)))]
    _ = (ctilde / (m : ℝ)) * ∑ k : Fin m, rhoNormSq ρ (g k) := by
          rw [← Finset.mul_sum]
          exact congrArg ((ctilde / (m : ℝ)) * ·) (Finset.sum_congr rfl fun k _ ↦ by
            rw [rhoInner_self_eq_ofReal_rhoNormSq, Complex.ofReal_re])

end CondExpIdentity

/-! ### 3. Arbitrary-Bias Inverse-Polynomial Error for `slaterSumNN` -/
section ArbitraryBiasError

private lemma exp_decay_le_rpow_neg_eventually {d : ℕ} {c C_lp : ℝ} (hc : 0 < c)
    (hC_lp : 0 < C_lp) (D_ε : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      C_lp * (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) ≤ (n : ℝ) ^ (-(D_ε : ℝ)) := by
  let a : ℝ := c * Real.log 2
  have ha : 0 < a := mul_pos hc (Real.log_pos one_lt_two)
  have hlim : Tendsto (fun n : ℕ ↦ C_lp * (n : ℝ) ^ (D_ε : ℝ) * Real.exp (-(a * (n : ℝ))))
      atTop (𝓝 0) := by
    have h0 := (isLittleO_rpow_exp_pos_mul_atTop (s := (D_ε : ℝ)) ha).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ ↦ C_lp * (((fun x : ℝ ↦ x ^ (D_ε : ℝ) / Real.exp (a * x)) ∘
        Nat.cast) n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using h0.const_mul C_lp
    refine hmul.congr fun n ↦ ?_
    simp only [Function.comp_apply, div_eq_mul_inv, ← Real.exp_neg]
    ring
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with
    n hn_lim hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pow : (n : ℝ) ≤ (n : ℝ) ^ (1 + 1 / (d : ℝ)) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (1 + 1 / (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (le_add_of_nonneg_right (by positivity))
  have hexp_le : (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) ≤ Real.exp (-(a * (n : ℝ))) := by
    have h1 : (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) ≤ (2 : ℝ) ^ (-(c * (n : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (neg_le_neg (mul_le_mul_of_nonneg_left hn_pow hc.le))
    have h2 : (2 : ℝ) ^ (-(c * (n : ℝ))) = Real.exp (-(a * (n : ℝ))) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      congr 1
      dsimp only [a]
      ring
    exact h1.trans_eq h2
  have hprod_le : C_lp * Real.exp (-(a * (n : ℝ))) ≤ (n : ℝ) ^ (-(D_ε : ℝ)) := by
    have hpow_mul : (n : ℝ) ^ (D_ε : ℝ) * (n : ℝ) ^ (-(D_ε : ℝ)) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    calc C_lp * Real.exp (-(a * (n : ℝ)))
        = (C_lp * Real.exp (-(a * (n : ℝ)))) *
            ((n : ℝ) ^ (D_ε : ℝ) * (n : ℝ) ^ (-(D_ε : ℝ))) := by
          rw [hpow_mul, mul_one]
      _ = (C_lp * (n : ℝ) ^ (D_ε : ℝ) * Real.exp (-(a * (n : ℝ)))) *
            (n : ℝ) ^ (-(D_ε : ℝ)) := by ring
      _ ≤ 1 * (n : ℝ) ^ (-(D_ε : ℝ)) :=
          mul_le_mul_of_nonneg_right hn_lim.le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(D_ε : ℝ)) := one_mul _
  calc C_lp * (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ))))
      ≤ C_lp * Real.exp (-(a * (n : ℝ))) := mul_le_mul_of_nonneg_left hexp_le hC_lp.le
    _ ≤ (n : ℝ) ^ (-(D_ε : ℝ)) := hprod_le

/-- Arbitrary-bias inverse-polynomial absolute error bound for `slaterSumNN` using the adaptive
infrared cutoff `slaterAdaptiveCutoff`: for any `M_err : ℝ`, explicit polynomial exponents
`D_ε, D_N : ℕ` give an exactly antisymmetric deterministic Slater sum with conditional `L²`
squared error `≤ n^{-M_err}` uniformly over all typical weight matrices and all biases `b`. -/
theorem slaterSumNN_arbitrary_bias_error {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) {K : ℝ} (hK : 0 < K)
    (htail : HasUpperTailDecay τhat K) {C ctilde : ℝ} (hC : 0 < C) (hct : 0 < ctilde)
    (M_err : ℝ) :
    ∃ D_ε D_N : ℕ,
      let T : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((D_ε : ℝ) / K)
      let N : ℕ → ℕ := fun n ↦ n ^ D_N + 1
      let S : ∀ {m : ℕ} (n : ℕ),
          (Fin m → Config n d) → (Fin m → ℝ) → (Fin m → ℝ) → Config n d → ℂ :=
        fun {_} n W a b ↦
          slaterSumNN τhat (fun k ↦ slaterAdaptiveCutoff (W k)) (T n) (N n) W a b
      (∀ (m n : ℕ) (W : Fin m → Config n d) (a b : Fin m → ℝ), IsAntisymmetric (S n W a b)) ∧
        ∀ᶠ n : ℕ in atTop,
          ∀ {m : ℕ}, 0 < m → ∀ (W : Fin m → Config n d) (b : Fin m → ℝ) {δ : ℕ → ℝ},
            IsTypicalWeightMat C ctilde δ W →
            (∫ a : Fin m → ℝ,
              rhoNormSq (gaussEnv d) (fun x ↦ S n W a b x - antisym (twoLayerNN τ W a b) x)
                ∂(xavierHeAMeasure m ctilde)) ≤
              (n : ℝ) ^ (-M_err) := by
  let D_ε : ℕ := Nat.ceil (max M_err K) + 1
  let D_N : ℕ := Nat.ceil ((D_ε : ℝ) / K + 3 / 2 + (D_ε : ℝ)) + 1
  refine ⟨D_ε, D_N, ?_⟩
  dsimp only
  refine ⟨fun m n W a b ↦ isAntisymmetric_slaterSumNN _ _ _ _ _ _ _, ?_⟩
  have hD_ε_ge_M : M_err + 1 ≤ (D_ε : ℝ) := by
    have hceil : M_err ≤ (Nat.ceil (max M_err K) : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    push_cast [D_ε]
    linarith
  have hD_ε_ge_K : K + 1 ≤ (D_ε : ℝ) := by
    have hceil : K ≤ (Nat.ceil (max M_err K) : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    push_cast [D_ε]
    linarith
  have hD_ε_div_K_gt : 1 < (D_ε : ℝ) / K := (lt_div_iff₀ hK).mpr (by linarith)
  have hD_N_ge : (D_ε : ℝ) / K + 3 / 2 + (D_ε : ℝ) ≤ (D_N : ℝ) := by
    have hceil : (D_ε : ℝ) / K + 3 / 2 + (D_ε : ℝ) ≤
        (Nat.ceil ((D_ε : ℝ) / K + 3 / 2 + (D_ε : ℝ)) : ℝ) := Nat.le_ceil _
    push_cast [D_N]
    linarith
  rcases (hasFourierInversionDeg_def τ τhat deg).mp hfi with ⟨_, _, hint_abs, _⟩
  have hfi_all : HasFourierInversion τ τhat :=
    (hasFourierInversion_iff_exists_deg τ τhat).mpr ⟨deg, hfi⟩
  obtain ⟨c, hc, C_lp, hC_lp, C_hp, hC_hp, htrunc_ev⟩ :=
    exists_trunc_error_typical hd hfi horig hK htail hC hct
  have hexp_ev := exp_decay_le_rpow_neg_eventually (d := d) hc (mul_pos zero_lt_two hC_lp) D_ε
  let I₁ : ℝ := ∫ θ in {θ : ℝ | (1 : ℝ) < |θ|}, ‖τhat θ‖
  let C_disc : ℝ := (2 / Real.pi) * (Real.sqrt (2 * ctilde) / Real.sqrt (Real.exp 1)) * I₁ ^ 2
  have hC_disc_nn : 0 ≤ C_disc := by positivity
  let C_tot : ℝ := 1 + 2 * C_disc + 2 * C_hp
  have hC_tot_pos : 0 < C_tot := by positivity
  let n₀ : ℕ := max 1 (max (Nat.ceil ((2 * ctilde)⁻¹) + 1) (Nat.ceil (ctilde * C_tot)))
  filter_upwards [htrunc_ev, hexp_ev, eventually_ge_atTop n₀] with
    n htrunc_n hexp_n hn_large
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_large
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_ct_inv : (2 * ctilde)⁻¹ < (n : ℝ) := by
    have h1 : (Nat.ceil ((2 * ctilde)⁻¹) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_large)
    linarith [Nat.le_ceil ((2 * ctilde)⁻¹)]
  have hn_C_tot : ctilde * C_tot ≤ (n : ℝ) :=
    (Nat.le_ceil (ctilde * C_tot)).trans
      (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_large))
  let ε_n : ℝ := (n : ℝ) ^ (-(D_ε : ℝ))
  have hε_pos : 0 < ε_n := Real.rpow_pos_of_pos hn_pos _
  have hε_rpow : ε_n ^ (-1 / K) = (n : ℝ) ^ ((D_ε : ℝ) / K) := by
    dsimp only [ε_n]
    rw [← Real.rpow_mul hn_pos.le]
    congr 1
    field_simp [hK.ne']
  have hsqrt_lt : Real.sqrt ((n : ℝ) / (2 * ctilde)) < (n : ℝ) ^ ((D_ε : ℝ) / K) := by
    have hpow_gt : (2 * ctilde)⁻¹ < (n : ℝ) ^ (2 * ((D_ε : ℝ) / K) - 1) := by
      have hexp_ge1 : (1 : ℝ) ≤ 2 * ((D_ε : ℝ) / K) - 1 := by linarith
      calc (2 * ctilde)⁻¹ < (n : ℝ) := hn_ct_inv
        _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (2 * ((D_ε : ℝ) / K) - 1) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge1
    have hsq_lt : (n : ℝ) / (2 * ctilde) < ((n : ℝ) ^ ((D_ε : ℝ) / K)) ^ 2 := by
      calc (n : ℝ) / (2 * ctilde) = (n : ℝ) * (2 * ctilde)⁻¹ := div_eq_mul_inv _ _
        _ < (n : ℝ) * (n : ℝ) ^ (2 * ((D_ε : ℝ) / K) - 1) :=
            mul_lt_mul_of_pos_left hpow_gt hn_pos
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 * ((D_ε : ℝ) / K) - 1) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (2 * ((D_ε : ℝ) / K)) := by rw [← Real.rpow_add hn_pos]; ring_nf
        _ = ((n : ℝ) ^ ((D_ε : ℝ) / K)) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
            ring_nf
    calc Real.sqrt ((n : ℝ) / (2 * ctilde))
        < Real.sqrt (((n : ℝ) ^ ((D_ε : ℝ) / K)) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq_lt
      _ = (n : ℝ) ^ ((D_ε : ℝ) / K) := Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)
  intro m hm W b δ hW
  let T_n : ℝ := (n : ℝ) ^ ((D_ε : ℝ) / K)
  let N_n : ℕ := n ^ D_N + 1
  let g : Fin m → Config n d → ℂ := fun k x ↦
    slaterSumSingle τhat (slaterAdaptiveCutoff (W k)) T_n N_n (W k) (b k) x -
      antisym (singleNeuron τ (W k) (b k)) x
  have hg_mem : ∀ k : Fin m, MemLp (g k) 2 (prodMeasure (gaussEnv d)) := fun k ↦
    (memLp_slaterSumSingle (gaussEnv d) _ _ _ _ _ _).sub
      (memLp_two_antisym (gaussEnv d)
        (memLp_singleNeuron_of_hasFourierInversion_gaussEnv hfi_all (W k) (b k)))
  have hsingle_bd : ∀ k : Fin m, rhoNormSq (gaussEnv d) (g k) ≤ C_tot * ε_n := by
    intro k
    have hwk : IsTypicalSingleWeight C ctilde (W k) := hW.1 k
    obtain ⟨ht_ge1, htrunc_k⟩ := htrunc_n (W k) (b k) hwk
    have hcut_eq :
        slaterAdaptiveCutoff (W k) = (2 * Real.sqrt (d : ℝ) * configSupNorm (W k))⁻¹ := by
      rw [slaterAdaptiveCutoff_def]
      exact max_eq_left ht_ge1
    have hcut_lt : slaterAdaptiveCutoff (W k) < T_n := by
      rw [hcut_eq]
      exact (inv_two_sqrt_mul_configSupNorm_le hn1 hd hct hwk).trans_lt hsqrt_lt
    have htrunc_bd :
        rhoNormSq (gaussEnv d) (fun x ↦
          antisym (singleNeuron τ (W k) (b k)) x -
            truncAntisym τhat (slaterAdaptiveCutoff (W k)) T_n (W k) (b k) x) ≤
          C_lp * (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) + C_hp * ε_n := by
      have h1 := htrunc_k hε_pos (by rw [hε_rpow, ← hcut_eq]; exact hcut_lt)
      rwa [← hcut_eq, hε_rpow] at h1
    have hdisc_raw :=
      rhoNormSq_slaterSumSingle_sub_truncAntisym_le_of_pos (τhat := τhat) (N := N_n)
        (one_le_slaterAdaptiveCutoff (W k)) hcut_lt.le (Nat.succ_pos _)
        (hint_abs 1 zero_lt_one) (W k) (b k)
    have hw_norm_le : configNorm (W k) ≤ Real.sqrt (2 * ctilde) := by
      rw [configNorm_def]
      exact Real.sqrt_le_sqrt hwk.2.1
    have hN_inv : ((N_n : ℝ))⁻¹ ≤ (n : ℝ) ^ (-(D_N : ℝ)) := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
      refine inv_anti₀ (pow_pos hn_pos _) ?_
      dsimp only [N_n]
      push_cast
      linarith
    have hdisc_mid :
        (T_n / (N_n : ℝ)) * ((n : ℝ) ^ (3 / 2 : ℝ) * configNorm (W k) / Real.sqrt (Real.exp 1)) ≤
          (Real.sqrt (2 * ctilde) / Real.sqrt (Real.exp 1)) * ε_n := by
      have h1 :
          (T_n / (N_n : ℝ)) *
              ((n : ℝ) ^ (3 / 2 : ℝ) * configNorm (W k) / Real.sqrt (Real.exp 1)) ≤
            ((n : ℝ) ^ ((D_ε : ℝ) / K) * (n : ℝ) ^ (-(D_N : ℝ))) *
              ((n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (2 * ctilde) / Real.sqrt (Real.exp 1)) := by
        have hTN : T_n / (N_n : ℝ) ≤ (n : ℝ) ^ ((D_ε : ℝ) / K) * (n : ℝ) ^ (-(D_N : ℝ)) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hN_inv (Real.rpow_nonneg hn_pos.le _)
        have hcfg :
            (n : ℝ) ^ (3 / 2 : ℝ) * configNorm (W k) / Real.sqrt (Real.exp 1) ≤
              (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (2 * ctilde) / Real.sqrt (Real.exp 1) := by
          gcongr
        exact mul_le_mul hTN hcfg (by have := configNorm_nonneg (W k); positivity) (by positivity)
      have h2 :
          ((n : ℝ) ^ ((D_ε : ℝ) / K) * (n : ℝ) ^ (-(D_N : ℝ))) *
              ((n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (2 * ctilde) / Real.sqrt (Real.exp 1)) =
            (Real.sqrt (2 * ctilde) / Real.sqrt (Real.exp 1)) *
              (n : ℝ) ^ ((D_ε : ℝ) / K + 3 / 2 - (D_N : ℝ)) := by
        have hpow :
            (n : ℝ) ^ ((D_ε : ℝ) / K) * (n : ℝ) ^ (-(D_N : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ) =
              (n : ℝ) ^ ((D_ε : ℝ) / K + 3 / 2 - (D_N : ℝ)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1
          ring
        calc ((n : ℝ) ^ ((D_ε : ℝ) / K) * (n : ℝ) ^ (-(D_N : ℝ))) *
              ((n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (2 * ctilde) / Real.sqrt (Real.exp 1))
            = (Real.sqrt (2 * ctilde) / Real.sqrt (Real.exp 1)) *
                ((n : ℝ) ^ ((D_ε : ℝ) / K) * (n : ℝ) ^ (-(D_N : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
              ring
          _ = _ := by rw [hpow]
      have h3 : (n : ℝ) ^ ((D_ε : ℝ) / K + 3 / 2 - (D_N : ℝ)) ≤ ε_n :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hD_N_ge])
      exact h1.trans (h2.symm ▸ mul_le_mul_of_nonneg_left h3 (by positivity))
    have hdisc_bd :
        rhoNormSq (gaussEnv d) (fun x ↦
          slaterSumSingle τhat (slaterAdaptiveCutoff (W k)) T_n N_n (W k) (b k) x -
            truncAntisym τhat (slaterAdaptiveCutoff (W k)) T_n (W k) (b k) x) ≤
          C_disc * ε_n := by
      refine hdisc_raw.trans ?_
      have h1 :
          (2 / Real.pi) * (T_n / (N_n : ℝ)) *
              ((n : ℝ) ^ (3 / 2 : ℝ) * configNorm (W k) / Real.sqrt (Real.exp 1)) * I₁ ^ 2 =
            (2 / Real.pi) * ((T_n / (N_n : ℝ)) *
              ((n : ℝ) ^ (3 / 2 : ℝ) * configNorm (W k) / Real.sqrt (Real.exp 1))) * I₁ ^ 2 := by
        ring
      rw [h1]
      calc (2 / Real.pi) * ((T_n / (N_n : ℝ)) *
            ((n : ℝ) ^ (3 / 2 : ℝ) * configNorm (W k) / Real.sqrt (Real.exp 1))) * I₁ ^ 2
          ≤ (2 / Real.pi) * ((Real.sqrt (2 * ctilde) / Real.sqrt (Real.exp 1)) * ε_n) *
              I₁ ^ 2 := by gcongr
        _ = C_disc * ε_n := by dsimp only [C_disc]; ring
    have hint_tT : IntegrableOn τhat {θ : ℝ | slaterAdaptiveCutoff (W k) < |θ| ∧ |θ| ≤ T_n} :=
      (hint_abs 1 zero_lt_one).mono_set fun θ hθ ↦
        lt_of_le_of_lt (one_le_slaterAdaptiveCutoff (W k)) hθ.1
    have hmem_trunc :
        MemLp (truncAntisym τhat (slaterAdaptiveCutoff (W k)) T_n (W k) (b k)) 2
          (prodMeasure (gaussEnv d)) :=
      memLp_truncAntisym (gaussEnv d) hint_tT (W k) (b k)
    have hmem1 :
        MemLp (fun x ↦ slaterSumSingle τhat (slaterAdaptiveCutoff (W k)) T_n N_n (W k) (b k) x -
          truncAntisym τhat (slaterAdaptiveCutoff (W k)) T_n (W k) (b k) x) 2
          (prodMeasure (gaussEnv d)) :=
      (memLp_slaterSumSingle (gaussEnv d) _ _ _ _ _ _).sub hmem_trunc
    have hmem2 :
        MemLp (fun x ↦ truncAntisym τhat (slaterAdaptiveCutoff (W k)) T_n (W k) (b k) x -
          antisym (singleNeuron τ (W k) (b k)) x) 2 (prodMeasure (gaussEnv d)) :=
      hmem_trunc.sub
        (memLp_two_antisym (gaussEnv d)
          (memLp_singleNeuron_of_hasFourierInversion_gaussEnv hfi_all (W k) (b k)))
    have hsplit : g k = fun x ↦
        (slaterSumSingle τhat (slaterAdaptiveCutoff (W k)) T_n N_n (W k) (b k) x -
          truncAntisym τhat (slaterAdaptiveCutoff (W k)) T_n (W k) (b k) x) +
          (truncAntisym τhat (slaterAdaptiveCutoff (W k)) T_n (W k) (b k) x -
            antisym (singleNeuron τ (W k) (b k)) x) := by
      ext x
      dsimp only [g]
      ring
    have hflip :
        rhoNormSq (gaussEnv d) (fun x ↦
          truncAntisym τhat (slaterAdaptiveCutoff (W k)) T_n (W k) (b k) x -
            antisym (singleNeuron τ (W k) (b k)) x) =
          rhoNormSq (gaussEnv d) (fun x ↦
            antisym (singleNeuron τ (W k) (b k)) x -
              truncAntisym τhat (slaterAdaptiveCutoff (W k)) T_n (W k) (b k) x) := by
      simp only [rhoNormSq_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [norm_sub_rev])
    calc rhoNormSq (gaussEnv d) (g k)
        ≤ 2 * rhoNormSq (gaussEnv d) (fun x ↦
            slaterSumSingle τhat (slaterAdaptiveCutoff (W k)) T_n N_n (W k) (b k) x -
              truncAntisym τhat (slaterAdaptiveCutoff (W k)) T_n (W k) (b k) x) +
            2 * rhoNormSq (gaussEnv d) (fun x ↦
              truncAntisym τhat (slaterAdaptiveCutoff (W k)) T_n (W k) (b k) x -
                antisym (singleNeuron τ (W k) (b k)) x) := by
          rw [hsplit]
          exact rhoNormSq_add_le_two_mul (gaussEnv d) hmem1 hmem2
      _ ≤ 2 * (C_disc * ε_n) +
            2 * (C_lp * (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) + C_hp * ε_n) := by
          rw [hflip]
          exact add_le_add (mul_le_mul_of_nonneg_left hdisc_bd zero_le_two)
            (mul_le_mul_of_nonneg_left htrunc_bd zero_le_two)
      _ = (2 * C_lp) * (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) +
            (2 * C_disc + 2 * C_hp) * ε_n := by ring
      _ ≤ ε_n + (2 * C_disc + 2 * C_hp) * ε_n := add_le_add hexp_n le_rfl
      _ = C_tot * ε_n := by dsimp only [C_tot]; ring
  have hdiff_eq : ∀ a : Fin m → ℝ,
      (fun x ↦ slaterSumNN τhat (fun k ↦ slaterAdaptiveCutoff (W k))
          ((n : ℝ) ^ ((D_ε : ℝ) / K)) (n ^ D_N + 1) W a b x -
          antisym (twoLayerNN τ W a b) x) =
        fun x ↦ ∑ k : Fin m, (a k : ℂ) * g k x := fun a ↦ by
    ext x
    rw [slaterSumNN_apply, antisym_twoLayerNN, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g, T_n, N_n]
    ring
  simp_rw [hdiff_eq]
  rw [condExp_sum_mul_rhoNormSq (gaussEnv d) g hg_mem hct.le]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_le : (ctilde / (m : ℝ)) * ∑ k : Fin m, rhoNormSq (gaussEnv d) (g k) ≤
      (ctilde * C_tot) * ε_n := by
    calc (ctilde / (m : ℝ)) * ∑ k : Fin m, rhoNormSq (gaussEnv d) (g k)
        ≤ (ctilde / (m : ℝ)) * ∑ _k : Fin m, (C_tot * ε_n) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hsingle_bd k) (by positivity)
      _ = (ctilde / (m : ℝ)) * ((m : ℝ) * (C_tot * ε_n)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (ctilde * C_tot) * ε_n := by field_simp [hm_ne]
  have hpref_le : (ctilde * C_tot) * (n : ℝ) ^ (-1 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_one hn_pos).mpr hn_C_tot
  have hpow_split : (n : ℝ) ^ (-(D_ε : ℝ)) =
      (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-((D_ε : ℝ) - 1)) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  have htail_rpow : (n : ℝ) ^ (-((D_ε : ℝ) - 1)) ≤ (n : ℝ) ^ (-M_err) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  calc (ctilde / (m : ℝ)) * ∑ k : Fin m, rhoNormSq (gaussEnv d) (g k)
      ≤ (ctilde * C_tot) * ε_n := hsum_le
    _ = ((ctilde * C_tot) * (n : ℝ) ^ (-1 : ℝ)) * (n : ℝ) ^ (-((D_ε : ℝ) - 1)) := by
        dsimp only [ε_n]
        rw [hpow_split]
        ring
    _ ≤ 1 * (n : ℝ) ^ (-M_err) :=
        mul_le_mul hpref_le htail_rpow (Real.rpow_nonneg hn_pos.le _) zero_le_one
    _ = (n : ℝ) ^ (-M_err) := one_mul _

end ArbitraryBiasError

/-! ### 4. Main Deterministic Polynomial-Time Algorithm (`thm:efficient_multiplicative_error`) -/
section EfficientAlgorithmMain

/-- Deterministic polynomial-time Slater algorithm for explicitly antisymmetrized two-layer
neural networks with generalized rough activation (`thm:efficient_multiplicative_error`,
`main_jml.tex:505-510`, `1157-1160`): achieves any inverse-polynomial relative error `ε(n)`
with polynomial Slater determinant count and evaluation operation count, exact antisymmetry,
and the same error bound under arbitrary hidden-layer biases `b`. -/
theorem efficient_multiplicative_error {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) {K : ℝ} (hrough : IsGeneralizedRoughActivation τhat K)
    {ctilde : ℝ} (hct_lo : 1 / 2 ≤ ctilde) (hct_hi : ctilde ≤ 2)
    {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {C' : ℝ} (hm_poly : ∃ C_m : ℝ, ∀ᶠ n in atTop, (m n : ℝ) ≤ C_m * (n : ℝ) ^ C')
    {ε : ℕ → ℝ} {c_ε M_ε : ℝ} (hc_ε : 0 < c_ε)
    (hε : ∀ᶠ n : ℕ in atTop, c_ε * (n : ℝ) ^ (-M_ε) ≤ ε n) :
    ∃ (C_typ : ℝ) (D_ε D_N : ℕ) (C_det : ℝ) (D_det : ℕ),
      1 < C_typ ∧ 0 < C_det ∧
      let T : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((D_ε : ℝ) / K)
      let N : ℕ → ℕ := fun n ↦ n ^ D_N + 1
      let S : ∀ (n : ℕ),
          (Fin (m n) → Config n d) → (Fin (m n) → ℝ) → (Fin (m n) → ℝ) → Config n d → ℂ :=
        fun n W a b ↦
          slaterSumNN τhat (fun k ↦ slaterAdaptiveCutoff (W k)) (T n) (N n) W a b
      (∀ (n : ℕ) (W : Fin (m n) → Config n d) (a b : Fin (m n) → ℝ),
          IsAntisymmetric (S n W a b)) ∧
        (∀ᶠ n : ℕ in atTop,
          (slaterDetCount (m n) (N n) : ℝ) ≤ C_det * (n : ℝ) ^ D_det ∧
          (slaterEvalOpsCount (m n) n (N n) : ℝ) ≤ C_det * (n : ℝ) ^ (D_det + 3)) ∧
        Tendsto (fun n ↦ (xavierHeWMeasure (m n) n d ctilde).real
          {W | IsTypicalWeightMat C_typ ctilde (concreteDelta d) W}) atTop (𝓝 1) ∧
        ∀ᶠ n : ℕ in atTop,
          ∀ W : Fin (m n) → Config n d,
            IsTypicalWeightMat C_typ ctilde (concreteDelta d) W →
            0 < (∫ a : Fin (m n) → ℝ,
              rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
                ∂(xavierHeAMeasure (m n) ctilde)) ∧
            (∫ a : Fin (m n) → ℝ,
              rhoNormSq (gaussEnv d)
                (fun x ↦ S n W a 0 x - antisym (twoLayerNN τ W a 0) x)
                ∂(xavierHeAMeasure (m n) ctilde)) ≤
              ε n * ∫ a : Fin (m n) → ℝ,
                rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
                  ∂(xavierHeAMeasure (m n) ctilde) ∧
            ∀ b : Fin (m n) → ℝ,
              (∫ a : Fin (m n) → ℝ,
                rhoNormSq (gaussEnv d)
                  (fun x ↦ S n W a b x - antisym (twoLayerNN τ W a b) x)
                  ∂(xavierHeAMeasure (m n) ctilde)) ≤
                ε n * ∫ a : Fin (m n) → ℝ,
                  rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
                    ∂(xavierHeAMeasure (m n) ctilde) := by
  rcases (isGeneralizedRoughActivation_def τhat K).mp hrough with ⟨hK, htail, _, _, _⟩
  have hct : 0 < ctilde := by linarith
  obtain ⟨C_m, hCm⟩ := hm_poly
  obtain ⟨C_typ, c_lb, p_lb, hC_typ, hc_lb, htend, hlb_ev⟩ :=
    rough_activation_poly_lower_bound hd hfi horig hrough hct_lo hct_hi hm_pos ⟨C_m, hCm⟩
  have hC_typ_pos : 0 < C_typ := zero_lt_one.trans hC_typ
  let M_err : ℝ := M_ε + (1 + 2 / (d : ℝ)) * K + (p_lb : ℝ) + 1
  obtain ⟨D_ε, D_N, hS_anti, hS_err⟩ :=
    slaterSumNN_arbitrary_bias_error hd hfi horig hK htail hC_typ_pos hct M_err
  let C_det : ℝ := 4 * max C_m 1
  let D_det : ℕ := Nat.ceil (max C' 0) + D_N
  have hC_det_pos : 0 < C_det := by
    have h1 : (1 : ℝ) ≤ max C_m 1 := le_max_right _ _
    positivity
  refine ⟨C_typ, D_ε, D_N, C_det, D_det, hC_typ, hC_det_pos, ?_⟩
  dsimp only
  refine ⟨fun n W a b ↦ hS_anti (m n) n W a b, ?_, htend, ?_⟩
  · filter_upwards [hCm, eventually_ge_atTop 1] with n hn_m hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hm_le : (m n : ℝ) ≤ max C_m 1 * (n : ℝ) ^ Nat.ceil (max C' 0) := by
      have hCm_le : C_m ≤ max C_m 1 := le_max_left _ _
      have hC'_le : C' ≤ (Nat.ceil (max C' 0) : ℝ) :=
        (le_max_left _ _).trans (Nat.le_ceil _)
      calc (m n : ℝ) ≤ C_m * (n : ℝ) ^ C' := hn_m
        _ ≤ max C_m 1 * (n : ℝ) ^ C' :=
            mul_le_mul_of_nonneg_right hCm_le (Real.rpow_nonneg (by positivity) _)
        _ ≤ max C_m 1 * (n : ℝ) ^ (Nat.ceil (max C' 0) : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_right _ _))
            exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hC'_le
        _ = max C_m 1 * (n : ℝ) ^ Nat.ceil (max C' 0) := by rw [Real.rpow_natCast]
    have hN_le : ((n ^ D_N + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ D_N := by
      have hpow : (1 : ℝ) ≤ (n : ℝ) ^ D_N := one_le_pow₀ hn_ge1
      push_cast
      linarith
    have hdet_le : (slaterDetCount (m n) (n ^ D_N + 1) : ℝ) ≤ C_det * (n : ℝ) ^ D_det := by
      rw [slaterDetCount_def]
      push_cast
      calc 2 * (m n : ℝ) * ((n : ℝ) ^ D_N + 1)
          ≤ 2 * (max C_m 1 * (n : ℝ) ^ Nat.ceil (max C' 0)) * (2 * (n : ℝ) ^ D_N) := by
            have h1 : ((n ^ D_N + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ D_N := hN_le
            push_cast at h1
            exact mul_le_mul (mul_le_mul_of_nonneg_left hm_le zero_le_two) h1 (by positivity)
              (by positivity)
        _ = C_det * (n : ℝ) ^ D_det := by
            dsimp only [C_det, D_det]
            rw [pow_add]
            ring
    refine ⟨hdet_le, ?_⟩
    rw [slaterEvalOpsCount_def]
    have heval : (2 * m n * (n ^ D_N + 1) * n ^ 3 : ℝ) =
        (slaterDetCount (m n) (n ^ D_N + 1) : ℝ) * (n : ℝ) ^ 3 := by
      rw [slaterDetCount_def]
      push_cast
      ring
    push_cast
    rw [heval]
    calc (slaterDetCount (m n) (n ^ D_N + 1) : ℝ) * (n : ℝ) ^ 3
        ≤ (C_det * (n : ℝ) ^ D_det) * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hdet_le (by positivity)
      _ = C_det * (n : ℝ) ^ (D_det + 3) := by rw [pow_add]; ring
  · filter_upwards [hS_err, hlb_ev, hε, eventually_ge_atTop (max 3 (Nat.ceil (c_ε * c_lb)⁻¹))]
      with n hS_n hlb_n hε_n hn_large
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn_large
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      refine Real.log_le_log (Real.exp_pos 1) ?_
      have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      exact le_trans Real.exp_one_lt_d9.le (by linarith)
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog_ge1
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hlog_zpow : (n : ℝ) ^ (-(p_lb : ℝ)) ≤ (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) := by
      rw [show (-(p_lb : ℝ)) = -((p_lb : ℕ) : ℝ) from rfl, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hlog_pos p_lb) (pow_le_pow_left₀ hlog_pos.le hlog_le p_lb)
    have hinv_le : (n : ℝ) ^ (-1 : ℝ) ≤ c_ε * c_lb := by
      have hceil : (c_ε * c_lb)⁻¹ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn_large)
      rw [Real.rpow_neg_one]
      exact (inv_le_comm₀ hn_pos (mul_pos hc_ε hc_lb)).mpr hceil
    have hε_pos : 0 < ε n := lt_of_lt_of_le (by positivity) hε_n
    have hM_err_le :
        (n : ℝ) ^ (-M_err) ≤
          ε n * (c_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) *
            (Real.log (n : ℝ)) ^ (-(p_lb : ℤ))) := by
      have hsplit : (n : ℝ) ^ (-M_err) =
          (n : ℝ) ^ (-1 : ℝ) *
            ((n : ℝ) ^ (-M_ε) * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) *
              (n : ℝ) ^ (-(p_lb : ℝ))) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1
        dsimp only [M_err]
        ring
      calc (n : ℝ) ^ (-M_err)
          ≤ (c_ε * c_lb) *
              ((n : ℝ) ^ (-M_ε) * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) *
                (Real.log (n : ℝ)) ^ (-(p_lb : ℤ))) := by
            rw [hsplit]
            exact mul_le_mul hinv_le
              (mul_le_mul_of_nonneg_left hlog_zpow (by positivity))
              (by positivity) (by positivity)
        _ = (c_ε * (n : ℝ) ^ (-M_ε)) *
              (c_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) *
                (Real.log (n : ℝ)) ^ (-(p_lb : ℤ))) := by ring
        _ ≤ ε n *
              (c_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) *
                (Real.log (n : ℝ)) ^ (-(p_lb : ℤ))) :=
            mul_le_mul_of_nonneg_right hε_n (by positivity)
    intro W hW
    have hlb_W := hlb_n W hW
    have hlb_pos :
        0 < c_lb * (n : ℝ) ^ (-((1 + 2 / (d : ℝ)) * K)) * (Real.log (n : ℝ)) ^ (-(p_lb : ℤ)) :=
      by positivity
    have hrhs_pos : 0 < ∫ a : Fin (m n) → ℝ,
        rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
          ∂(xavierHeAMeasure (m n) ctilde) := lt_of_lt_of_le hlb_pos hlb_W
    have herr_all : ∀ b : Fin (m n) → ℝ,
        (∫ a : Fin (m n) → ℝ,
          rhoNormSq (gaussEnv d)
            (fun x ↦ slaterSumNN τhat (fun k ↦ slaterAdaptiveCutoff (W k))
                ((n : ℝ) ^ ((D_ε : ℝ) / K)) (n ^ D_N + 1) W a b x -
              antisym (twoLayerNN τ W a b) x)
            ∂(xavierHeAMeasure (m n) ctilde)) ≤
          ε n * ∫ a : Fin (m n) → ℝ,
            rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
              ∂(xavierHeAMeasure (m n) ctilde) := fun b ↦
      (hS_n (hm_pos n) W b hW).trans
        (hM_err_le.trans (mul_le_mul_of_nonneg_left hlb_W hε_pos.le))
    exact ⟨hrhs_pos, herr_all 0, herr_all⟩

/-- Specialization of `efficient_multiplicative_error` to rough activations
`IsRoughActivation τhat k` (`1 < k`), yielding tail decay exponent `K = 2 * k - 1`. -/
theorem efficient_multiplicative_error_of_isRough {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) {k : ℝ} (hrough : IsRoughActivation τhat k)
    (hint2 : ∀ t > 0, IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|})
    {ctilde : ℝ} (hct_lo : 1 / 2 ≤ ctilde) (hct_hi : ctilde ≤ 2)
    {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {C' : ℝ} (hm_poly : ∃ C_m : ℝ, ∀ᶠ n in atTop, (m n : ℝ) ≤ C_m * (n : ℝ) ^ C')
    {ε : ℕ → ℝ} {c_ε M_ε : ℝ} (hc_ε : 0 < c_ε)
    (hε : ∀ᶠ n : ℕ in atTop, c_ε * (n : ℝ) ^ (-M_ε) ≤ ε n) :
    ∃ (C_typ : ℝ) (D_ε D_N : ℕ) (C_det : ℝ) (D_det : ℕ),
      1 < C_typ ∧ 0 < C_det ∧
      let T : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((D_ε : ℝ) / (2 * k - 1))
      let N : ℕ → ℕ := fun n ↦ n ^ D_N + 1
      let S : ∀ (n : ℕ),
          (Fin (m n) → Config n d) → (Fin (m n) → ℝ) → (Fin (m n) → ℝ) → Config n d → ℂ :=
        fun n W a b ↦
          slaterSumNN τhat (fun k ↦ slaterAdaptiveCutoff (W k)) (T n) (N n) W a b
      (∀ (n : ℕ) (W : Fin (m n) → Config n d) (a b : Fin (m n) → ℝ),
          IsAntisymmetric (S n W a b)) ∧
        (∀ᶠ n : ℕ in atTop,
          (slaterDetCount (m n) (N n) : ℝ) ≤ C_det * (n : ℝ) ^ D_det ∧
          (slaterEvalOpsCount (m n) n (N n) : ℝ) ≤ C_det * (n : ℝ) ^ (D_det + 3)) ∧
        Tendsto (fun n ↦ (xavierHeWMeasure (m n) n d ctilde).real
          {W | IsTypicalWeightMat C_typ ctilde (concreteDelta d) W}) atTop (𝓝 1) ∧
        ∀ᶠ n : ℕ in atTop,
          ∀ W : Fin (m n) → Config n d,
            IsTypicalWeightMat C_typ ctilde (concreteDelta d) W →
            0 < (∫ a : Fin (m n) → ℝ,
              rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
                ∂(xavierHeAMeasure (m n) ctilde)) ∧
            (∫ a : Fin (m n) → ℝ,
              rhoNormSq (gaussEnv d)
                (fun x ↦ S n W a 0 x - antisym (twoLayerNN τ W a 0) x)
                ∂(xavierHeAMeasure (m n) ctilde)) ≤
              ε n * ∫ a : Fin (m n) → ℝ,
                rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
                  ∂(xavierHeAMeasure (m n) ctilde) ∧
            ∀ b : Fin (m n) → ℝ,
              (∫ a : Fin (m n) → ℝ,
                rhoNormSq (gaussEnv d)
                  (fun x ↦ S n W a b x - antisym (twoLayerNN τ W a b) x)
                  ∂(xavierHeAMeasure (m n) ctilde)) ≤
                ε n * ∫ a : Fin (m n) → ℝ,
                  rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a 0))
                    ∂(xavierHeAMeasure (m n) ctilde) := by
  have hmeas : Measurable τhat := ((hasFourierInversionDeg_def τ τhat deg).mp hfi).2.1
  exact efficient_multiplicative_error hd hfi horig
    (hrough.isGeneralizedRoughActivation hmeas hint2) hct_lo hct_hi hm_pos hm_poly hc_ε hε

/-- Non-vacuity witness for `efficient_multiplicative_error` using `reluAct` (`K = 3`) in
dimension `d = 1` under Xavier initialization (`ctilde = 1`), width `m(n) = n + 1`, and relative
error schedule `ε(n) = n⁻¹`: asymptotically the typical well-separated weight locus is nonempty
with probability tending to `1`, both conditional second moments are strictly positive, and the
multiplicative relative error ratio is at most `n⁻¹`. -/
theorem exists_efficient_multiplicative_error_nonvacuous :
    ∃ (C_typ : ℝ) (D_ε D_N : ℕ) (C_det : ℝ) (D_det : ℕ),
      1 < C_typ ∧ 0 < C_det ∧
      let T : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((D_ε : ℝ) / 3)
      let N : ℕ → ℕ := fun n ↦ n ^ D_N + 1
      let S : ∀ (n : ℕ),
          (Fin (n + 1) → Config n 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → Config n 1 → ℂ :=
        fun n W a b ↦
          slaterSumNN reluHat (fun k ↦ slaterAdaptiveCutoff (W k)) (T n) (N n) W a b
      (∀ (n : ℕ) (W : Fin (n + 1) → Config n 1) (a b : Fin (n + 1) → ℝ),
          IsAntisymmetric (S n W a b)) ∧
        (∀ᶠ n : ℕ in atTop,
          (slaterDetCount (n + 1) (N n) : ℝ) ≤ C_det * (n : ℝ) ^ D_det ∧
          (slaterEvalOpsCount (n + 1) n (N n) : ℝ) ≤ C_det * (n : ℝ) ^ (D_det + 3)) ∧
        Tendsto (fun n ↦ (xavierHeWMeasure (n + 1) n 1 1).real
          {W | IsTypicalWeightMat C_typ 1 (concreteDelta 1) W}) atTop (𝓝 1) ∧
        ∀ᶠ n : ℕ in atTop,
          0 < (xavierHeWMeasure (n + 1) n 1 1).real
              {W | IsTypicalWeightMat C_typ 1 (concreteDelta 1) W} ∧
            {W : Fin (n + 1) → Config n 1 |
              IsTypicalWeightMat C_typ 1 (concreteDelta 1) W}.Nonempty ∧
            ∀ W : Fin (n + 1) → Config n 1,
              IsTypicalWeightMat C_typ 1 (concreteDelta 1) W →
              0 < (∫ a : Fin (n + 1) → ℝ,
                rhoNormSq (gaussEnv 1) (antisym (twoLayerNN reluAct W a 0))
                  ∂(xavierHeAMeasure (n + 1) 1)) ∧
              0 < (∫ a : Fin (n + 1) → ℝ,
                rhoNormSq (gaussEnv 1) (S n W a 0)
                  ∂(xavierHeAMeasure (n + 1) 1)) ∧
              (∫ a : Fin (n + 1) → ℝ,
                rhoNormSq (gaussEnv 1)
                  (fun x ↦ S n W a 0 x - antisym (twoLayerNN reluAct W a 0) x)
                  ∂(xavierHeAMeasure (n + 1) 1)) ≤
                (n : ℝ)⁻¹ * ∫ a : Fin (n + 1) → ℝ,
                  rhoNormSq (gaussEnv 1) (antisym (twoLayerNN reluAct W a 0))
                    ∂(xavierHeAMeasure (n + 1) 1) ∧
              (∫ a : Fin (n + 1) → ℝ,
                rhoNormSq (gaussEnv 1)
                  (fun x ↦ S n W a 0 x - antisym (twoLayerNN reluAct W a 0) x)
                  ∂(xavierHeAMeasure (n + 1) 1)) /
                  (∫ a : Fin (n + 1) → ℝ,
                    rhoNormSq (gaussEnv 1) (antisym (twoLayerNN reluAct W a 0))
                      ∂(xavierHeAMeasure (n + 1) 1)) ≤ (n : ℝ)⁻¹ := by
  have hm_poly : ∃ C_m : ℝ, ∀ᶠ n in atTop, ((n + 1 : ℕ) : ℝ) ≤ C_m * (n : ℝ) ^ (1 : ℝ) := by
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [Real.rpow_one]
    push_cast
    linarith
  have hε : ∀ᶠ n : ℕ in atTop, (1 : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ)⁻¹ := by
    refine Eventually.of_forall fun n ↦ ?_
    rw [one_mul, Real.rpow_neg_one]
  obtain ⟨C_typ, D_ε, D_N, C_det, D_det, hC_typ, hC_det, hanti, hcounts, htend, hmain⟩ :=
    efficient_multiplicative_error (d := 1) (deg := 1) Nat.one_pos
      hasFourierInversionDeg_reluAct hasPolyOriginBound_reluHat
      isGeneralizedRoughActivation_reluHat (ctilde := 1) (by norm_num) (by norm_num)
      (m := fun n ↦ n + 1) (fun n ↦ Nat.succ_pos n) hm_poly zero_lt_one hε
  refine ⟨C_typ, D_ε, D_N, C_det, D_det, hC_typ, hC_det, hanti, hcounts, htend, ?_⟩
  dsimp only at hanti hcounts hmain ⊢
  filter_upwards [htend.eventually (lt_mem_nhds zero_lt_one), hmain, eventually_ge_atTop 4] with
    n hpos_prob hn_main hn4
  have hne : {W : Fin (n + 1) → Config n 1 |
      IsTypicalWeightMat C_typ 1 (concreteDelta 1) W}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measureReal_empty] at hpos_prob
    exact lt_irrefl 0 hpos_prob
  refine ⟨hpos_prob, hne, fun W hW ↦ ?_⟩
  obtain ⟨hrhs_pos, hmult, _⟩ := hn_main W hW
  let T_n : ℝ := (n : ℝ) ^ ((D_ε : ℝ) / 3)
  let N_n : ℕ := n ^ D_N + 1
  let s_k : Fin (n + 1) → Config n 1 → ℂ := fun k ↦
    slaterSumSingle reluHat (slaterAdaptiveCutoff (W k)) T_n N_n (W k) 0
  let f_k : Fin (n + 1) → Config n 1 → ℂ := fun k ↦ antisym (singleNeuron reluAct (W k) 0)
  let d_k : Fin (n + 1) → Config n 1 → ℂ := fun k x ↦ s_k k x - f_k k x
  have hs_mem : ∀ k : Fin (n + 1), MemLp (s_k k) 2 (prodMeasure (gaussEnv 1)) := fun k ↦
    memLp_slaterSumSingle (gaussEnv 1) _ _ _ _ _ _
  have hf_mem : ∀ k : Fin (n + 1), MemLp (f_k k) 2 (prodMeasure (gaussEnv 1)) := fun k ↦
    memLp_two_antisym (gaussEnv 1)
      (memLp_singleNeuron_of_hasFourierInversion_gaussEnv hasFourierInversion_reluAct (W k) 0)
  have hd_mem : ∀ k : Fin (n + 1), MemLp (d_k k) 2 (prodMeasure (gaussEnv 1)) := fun k ↦
    (hs_mem k).sub (hf_mem k)
  have hf_eq : ∀ a : Fin (n + 1) → ℝ,
      antisym (twoLayerNN reluAct W a 0) = fun x ↦ ∑ k : Fin (n + 1), (a k : ℂ) * f_k k x :=
    fun a ↦ by ext x; exact antisym_twoLayerNN reluAct W a 0 x
  have hS_eq : ∀ a : Fin (n + 1) → ℝ,
      slaterSumNN reluHat (fun k ↦ slaterAdaptiveCutoff (W k)) T_n N_n W a 0 =
        fun x ↦ ∑ k : Fin (n + 1), (a k : ℂ) * s_k k x :=
    fun a ↦ by ext x; exact slaterSumNN_apply reluHat _ T_n N_n W a 0 x
  have hdiff_eq : ∀ a : Fin (n + 1) → ℝ,
      (fun x ↦ slaterSumNN reluHat (fun k ↦ slaterAdaptiveCutoff (W k)) T_n N_n W a 0 x -
          antisym (twoLayerNN reluAct W a 0) x) =
        fun x ↦ ∑ k : Fin (n + 1), (a k : ℂ) * d_k k x := fun a ↦ by
    ext x
    rw [slaterSumNN_apply, antisym_twoLayerNN, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [s_k, f_k, d_k]
    simp only [Pi.zero_apply]
    ring
  have hIf :
      ∫ a : Fin (n + 1) → ℝ, rhoNormSq (gaussEnv 1) (antisym (twoLayerNN reluAct W a 0))
          ∂(xavierHeAMeasure (n + 1) 1) =
        ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), rhoNormSq (gaussEnv 1) (f_k k) := by
    simp_rw [hf_eq]
    exact condExp_sum_mul_rhoNormSq (gaussEnv 1) f_k hf_mem zero_le_one
  have hIS :
      ∫ a : Fin (n + 1) → ℝ,
          rhoNormSq (gaussEnv 1)
            (slaterSumNN reluHat (fun k ↦ slaterAdaptiveCutoff (W k)) T_n N_n W a 0)
            ∂(xavierHeAMeasure (n + 1) 1) =
        ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), rhoNormSq (gaussEnv 1) (s_k k) := by
    simp_rw [hS_eq]
    exact condExp_sum_mul_rhoNormSq (gaussEnv 1) s_k hs_mem zero_le_one
  have hId :
      ∫ a : Fin (n + 1) → ℝ,
          rhoNormSq (gaussEnv 1)
            (fun x ↦ slaterSumNN reluHat (fun k ↦ slaterAdaptiveCutoff (W k)) T_n N_n W a 0 x -
              antisym (twoLayerNN reluAct W a 0) x)
            ∂(xavierHeAMeasure (n + 1) 1) =
        ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), rhoNormSq (gaussEnv 1) (d_k k) := by
    simp_rw [hdiff_eq]
    exact condExp_sum_mul_rhoNormSq (gaussEnv 1) d_k hd_mem zero_le_one
  have hpt : ∀ k : Fin (n + 1),
      rhoNormSq (gaussEnv 1) (f_k k) ≤
        2 * rhoNormSq (gaussEnv 1) (s_k k) + 2 * rhoNormSq (gaussEnv 1) (d_k k) := by
    intro k
    have hsplit : f_k k = fun x ↦ s_k k x + (-d_k k x) := by
      ext x
      dsimp only [d_k]
      ring
    have hneg_norm :
        rhoNormSq (gaussEnv 1) (-d_k k) = rhoNormSq (gaussEnv 1) (d_k k) := by
      simp [rhoNormSq_def]
    rw [hsplit]
    exact (rhoNormSq_add_le_two_mul (gaussEnv 1) (hs_mem k) (hd_mem k).neg).trans_eq
      (by rw [hneg_norm])
  have hineq :
      ∫ a : Fin (n + 1) → ℝ, rhoNormSq (gaussEnv 1) (antisym (twoLayerNN reluAct W a 0))
          ∂(xavierHeAMeasure (n + 1) 1) ≤
        2 * (∫ a : Fin (n + 1) → ℝ,
            rhoNormSq (gaussEnv 1)
              (slaterSumNN reluHat (fun k ↦ slaterAdaptiveCutoff (W k)) T_n N_n W a 0)
              ∂(xavierHeAMeasure (n + 1) 1)) +
          2 * (∫ a : Fin (n + 1) → ℝ,
            rhoNormSq (gaussEnv 1)
              (fun x ↦ slaterSumNN reluHat (fun k ↦ slaterAdaptiveCutoff (W k)) T_n N_n W a 0 x -
                antisym (twoLayerNN reluAct W a 0) x)
              ∂(xavierHeAMeasure (n + 1) 1)) := by
    rw [hIf, hIS, hId]
    have hsum_le : ∑ k : Fin (n + 1), rhoNormSq (gaussEnv 1) (f_k k) ≤
        ∑ k : Fin (n + 1), (2 * rhoNormSq (gaussEnv 1) (s_k k) +
          2 * rhoNormSq (gaussEnv 1) (d_k k)) := Finset.sum_le_sum fun k _ ↦ hpt k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    calc ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), rhoNormSq (gaussEnv 1) (f_k k)
        ≤ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            (2 * ∑ k : Fin (n + 1), rhoNormSq (gaussEnv 1) (s_k k) +
              2 * ∑ k : Fin (n + 1), rhoNormSq (gaussEnv 1) (d_k k)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * (((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              ∑ k : Fin (n + 1), rhoNormSq (gaussEnv 1) (s_k k)) +
            2 * (((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              ∑ k : Fin (n + 1), rhoNormSq (gaussEnv 1) (d_k k)) := by ring
  have hn_inv_le : (n : ℝ)⁻¹ ≤ 1 / 4 := by
    have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    exact (inv_anti₀ (by norm_num) hn4_r).trans_eq (by norm_num)
  have hS_pos : 0 < ∫ a : Fin (n + 1) → ℝ,
      rhoNormSq (gaussEnv 1)
        (slaterSumNN reluHat (fun k ↦ slaterAdaptiveCutoff (W k)) T_n N_n W a 0)
        ∂(xavierHeAMeasure (n + 1) 1) := by
    have h2 : 2 * (n : ℝ)⁻¹ *
        (∫ a : Fin (n + 1) → ℝ, rhoNormSq (gaussEnv 1) (antisym (twoLayerNN reluAct W a 0))
          ∂(xavierHeAMeasure (n + 1) 1)) ≤
        (1 / 2 : ℝ) *
          (∫ a : Fin (n + 1) → ℝ, rhoNormSq (gaussEnv 1) (antisym (twoLayerNN reluAct W a 0))
            ∂(xavierHeAMeasure (n + 1) 1)) := by
      have h1 : 2 * (n : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right h1 hrhs_pos.le
    linarith
  have hratio :
      (∫ a : Fin (n + 1) → ℝ,
        rhoNormSq (gaussEnv 1)
          (fun x ↦ slaterSumNN reluHat (fun k ↦ slaterAdaptiveCutoff (W k)) T_n N_n W a 0 x -
            antisym (twoLayerNN reluAct W a 0) x)
          ∂(xavierHeAMeasure (n + 1) 1)) /
        (∫ a : Fin (n + 1) → ℝ, rhoNormSq (gaussEnv 1) (antisym (twoLayerNN reluAct W a 0))
          ∂(xavierHeAMeasure (n + 1) 1)) ≤ (n : ℝ)⁻¹ :=
    (div_le_iff₀ hrhs_pos).mpr hmult
  exact ⟨hrhs_pos, hS_pos, hmult, hratio⟩

end EfficientAlgorithmMain

end Papers.arxiv_2205_12250

end
