module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos E. Nikolakakis, Farzin
   Haddadpour, Dionysios S. Kalogerias, Amin Karbasi, "Black-Box Generalization: Stability of
   Zeroth-Order Learning", arXiv:2202.06880 (v1), https://arxiv.org/abs/2202.06880. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06880.SingleQueryStability

/-!
# Dimension-Free, Constant-Stepsize, and Decreasing-Stepsize Bounds for Single-Query ZoSS

Formalization of the remaining single-query ZoSS generalization theorems and corollaries from
Nikolakakis, Haddadpour, Kalogerias, and Karbasi,
*Black-Box Generalization: Stability of Zeroth-Order Learning* (`arXiv:2202.06880v2`):

- **Dimension- and query-free bounded nonconvex generalization (Corollary 1)**:
  `corollary1_dimensional_free` and `corollary1_canonical`, eliminating the factor
  `Γ_K^d = 1 + √((3 d - 1) / K)` from both the stepsize schedule (`α_t ≤ C / t`) and the
  generalization bound via `Optimization.rpow_one_div_add_one_mul_le`.
- **Unbounded-loss constant-stepsize generalization (Theorem 2)**:
  `theorem2_nonconvex_unbounded_constant_log`, `theorem2_convex_unbounded_constant_log`,
  `theorem2_nonconvex_unbounded_constant_exp`, and `theorem2_unbounded_constant`, covering both
  the logarithmic stepsize regime (`ε_gen ≤ (2 + c) C L² / n` for both nonconvex and convex
  losses) and the exponential regime (`ε_gen ≤ L² (2 + c) (e^{C β} - 1) / (n β)`).
- **Unbounded-loss decreasing-stepsize generalization (Theorem 3)**:
  `theorem3_unbounded_decreasing` and `theorem3_canonical`.
- **Convex bounded-loss decreasing-stepsize time-splitting generalization (via Lemma 6)**:
  `theorem_convex_bounded_decreasing`.

## Source correspondence

- Corollary 1:
  `corollary1_dimensional_free`, `corollary1_canonical`.
- Theorem 2:
  `theorem2_nonconvex_unbounded_constant_log`, `theorem2_convex_unbounded_constant_log`,
  `theorem2_nonconvex_unbounded_constant_exp`, `theorem2_unbounded_constant`.
- Theorem 3:
  `theorem3_unbounded_decreasing`, `theorem3_canonical`.
- Convex bounded time-splitting companion (via Lemma 6 ):
  `theorem_convex_bounded_decreasing`.

## Formalization Notes

None for single-query ZoSS results in this file.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set PaperLib
open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2202_06880

section Helpers

private lemma eventDeltaZero_zero {Ω : Type*} (T : ℕ) {n : ℕ} (iStar : Fin n)
    (I : ℕ → Ω → Fin n) :
    eventDeltaZero T 0 iStar I = Set.univ := by
  ext ω
  simp [mem_eventDeltaZero_iff_forall (Nat.zero_le T)]

private lemma cond_eventDeltaZero_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℕ) {n : ℕ} (iStar : Fin n) (I : ℕ → Ω → Fin n) :
    P[|eventDeltaZero T 0 iStar I] = P := by
  rw [eventDeltaZero_zero, ProbabilityTheory.cond_univ]

private lemma rpow_le_one_add_of_nonneg_of_le_one {a p : ℝ} (ha : 0 ≤ a) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    a ^ p ≤ 1 + a := by
  by_cases ha1 : a ≤ 1
  · linarith [Real.rpow_le_one ha ha1 hp0]
  · push Not at ha1
    have hpow := Real.rpow_le_rpow_of_exponent_le ha1.le hp1
    rw [Real.rpow_one] at hpow
    linarith

private lemma one_add_mul_sqrt_nonneg {β α : ℝ} {d K : ℕ} (hβ : 0 ≤ β) (hα : 0 ≤ α) :
    0 ≤ 1 + β * α * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) :=
  add_nonneg zero_le_one (mul_nonneg (mul_nonneg hβ hα) (Real.sqrt_nonneg _))

private lemma one_add_zoss_factor_nonneg {d K n : ℕ} (hn : 1 ≤ n)
    {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) :
    0 ≤ 1 + β * α * gammaKd d K * (1 - 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hγ_nn : 0 ≤ gammaKd d K := zero_le_one.trans (one_le_gammaKd d K)
  have h01 : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.2 (div_le_one_of_le₀ (Nat.one_le_cast.2 hn) hn_pos.le)
  exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg hβ hα) hγ_nn) h01)

private lemma zoss_nonconvex_uncond_sum_generalization_le {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {β L μ_sm c M : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hc : 0 ≤ c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    {I : ℕ → Ω → Fin n} {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hI_meas : ∀ t : ℕ, Measurable (I t)) (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc 1 T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc 1 T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hM_sum : gammaKd d K * ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
      (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) ≤ M) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
      (2 + c) * L ^ 2 * M / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let B_stab : ℝ := (2 + c) * L * M / (n : ℝ)
  have h_stab : ∀ S S' : Fin n → Z, ∀ iStar : Fin n, differInOneEntry S S' iStar →
      ∫ ω, ‖zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T -
          zossIterate f K μ_sm α S' w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T‖ ∂P ≤
        B_stab := by
    intro S S' iStar hdiff
    have hcond := lemma3_zoss_stability_nonconvex hd hn hK (Nat.zero_le T) hsmooth hL_nn hL hμ_pos
      (fun t ht ↦ hα_nn t (by simpa using ht)) hdiff w₀ hI_meas hU_meas hstep_indep
      (fun t ht ↦ hIU_indep t (by simpa using ht))
      (fun t ht ↦ hUk_indep t (by simpa using ht))
      (fun t ht ↦ hI_law t (by simpa using ht)) hU_law
    rw [cond_eventDeltaZero_zero] at hcond
    have hC₀_le := zossBCoef_le hn_pos hβ (by positivity) hμ_le
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
        (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) :=
      Finset.sum_nonneg fun t ht ↦ mul_nonneg (hα_nn t ht) (Finset.prod_nonneg fun j hj ↦
        one_add_zoss_factor_nonneg hn hβ.le
          (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj)))
    have hB : 0 ≤ (2 + c) * L / (n : ℝ) := by positivity
    have h0 := mul_le_mul_of_nonneg_right hC₀_le hsum_nn
    have h0_eq :
        ((2 + c) * L * gammaKd d K / (n : ℝ)) *
          ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
            (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) =
        ((2 + c) * L / (n : ℝ)) *
          (gammaKd d K * ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
            (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ)))) := by ring
    have h1 :
        ((2 + c) * L / (n : ℝ)) *
          (gammaKd d K * ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
            (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ)))) ≤
        B_stab := by
      refine (mul_le_mul_of_nonneg_left hM_sum hB).trans_eq ?_
      dsimp only [B_stab]
      ring
    exact hcond.trans ((h0.trans_eq h0_eq).trans h1)
  have hgen := expected_lipschitz_generalization_le hn T hf_meas hL_nn hL hμ_pos α w₀ hf₀_int
    hI_meas hU_meas hU_law B_stab h_stab
  exact hgen.trans_eq (by dsimp only [B_stab]; ring)

end Helpers

/-! ### Section 1: Dimension- and Query-Free Bounded Nonconvex Generalization (Corollary 1) -/

section CorollaryOne

/-- **Dimension- and Query-Free Nonconvex Bounded Generalization (Corollary 1):**
for `[0, 1]`-bounded, `L`-Lipschitz (`0 ≤ L`), and `β`-smooth (`0 < β`) losses `f`, stepsizes
`0 ≤ α t ≤ C / t` (`0 < C`), and smoothing parameter
`0 < μ_sm ≤ c * L * Γ_K^d / (n * β * (3 + d)^{3/2})` (`0 < c`), the expected generalization error of
`T`-step single-query ZoSS (`1 ≤ T`, `1 ≤ n`, `1 ≤ d`, `1 ≤ K`) satisfies
`ε_gen ≤ ((1 + (β C)⁻¹)^2 * (1 + (2 + c) C L²)) * (3 T e / (2 n))`,
independent of both the ambient dimension `d` and the query count `K`. -/
theorem corollary1_dimensional_free {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure D]
    {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (hf_bound : ∀ w z, 0 ≤ f w z ∧ f w z ≤ 1) {β L μ_sm C c : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) (hc : 0 < c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / (t : ℝ))
    (w₀ : EuclideanSpace ℝ (Fin d)) {I : ℕ → Ω → Fin n}
    {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hI_meas : ∀ t : ℕ, Measurable (I t))
    (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc 1 T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc 1 T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
      ((1 + (β * C)⁻¹) ^ 2 * (1 + (2 + c) * C * L ^ 2)) *
        (3 * (T : ℝ) * Real.exp 1 / (2 * (n : ℝ))) := by
  have hγ_ge : 1 ≤ gammaKd d K := one_le_gammaKd d K
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one hγ_ge
  let C' : ℝ := C * gammaKd d K
  have hC' : 0 < C' := mul_pos hC hγ_pos
  have hα_le' : ∀ t ∈ Finset.Icc 1 T, α t ≤ C' / ((t : ℝ) * gammaKd d K) := fun t ht ↦ by
    refine (hα_le t ht).trans_eq ?_
    dsimp only [C']
    field_simp
  have hbase := theorem1_nonconvex_bounded_decreasing (P := P) (D := D) hd hn hK hT hf_meas
    hf_bound hβ hL_nn hL hsmooth hC' hc hμ_pos hμ_le hα_nn hα_le' w₀ hI_meas hU_meas
    hstep_indep hIU_indep hUk_indep hI_law hU_law
  have hCβ_pos : 0 < C * β := mul_pos hC hβ
  have hC'β_pos : 0 < C' * β := mul_pos hC' hβ
  have hp_pos : 0 < 1 / (C' * β + 1) := by positivity
  have hp_le1 : 1 / (C' * β + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hq_pos : 0 < C' * β / (C' * β + 1) := by positivity
  have hq_le1 : C' * β / (C' * β + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hinv_le : 1 + (C' * β)⁻¹ ≤ 1 + (β * C)⁻¹ := by
    have hle : C * β ≤ C' * β := by
      dsimp only [C']
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hγ_ge) hβ.le
    have hinv : (C' * β)⁻¹ ≤ (C * β)⁻¹ := inv_anti₀ hCβ_pos hle
    rw [mul_comm β C]
    linarith
  have hA_eq : (2 + c) * C' * L ^ 2 = ((2 + c) * C * L ^ 2) * gammaKd d K := by
    dsimp only [C']; ring
  have hrpow_split : ((2 + c) * C' * L ^ 2) ^ (1 / (C' * β + 1)) =
      ((2 + c) * C * L ^ 2) ^ (1 / (C' * β + 1)) *
        (gammaKd d K) ^ (1 / (1 + (C * β) * gammaKd d K)) := by
    rw [hA_eq, Real.mul_rpow (by positivity) hγ_pos.le]
    congr 2
    dsimp only [C']; ring
  have hA_rpow_le : ((2 + c) * C * L ^ 2) ^ (1 / (C' * β + 1)) ≤ 1 + (2 + c) * C * L ^ 2 :=
    rpow_le_one_add_of_nonneg_of_le_one (by positivity) hp_pos.le hp_le1
  have hγ_rpow_le : (gammaKd d K) ^ (1 / (1 + (C * β) * gammaKd d K)) ≤
      (3 / 2 : ℝ) * (1 + (β * C)⁻¹) := by
    rw [mul_comm β C]
    exact Optimization.rpow_one_div_add_one_mul_le hγ_ge hCβ_pos
  have heT_ge1 : (1 : ℝ) ≤ Real.exp 1 * (T : ℝ) := by
    have h1e : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1T : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
    exact one_le_mul_of_one_le_of_one_le h1e h1T
  have heT_rpow_le : (Real.exp 1 * (T : ℝ)) ^ (C' * β / (C' * β + 1)) ≤ Real.exp 1 * (T : ℝ) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le heT_ge1 hq_le1
    rwa [Real.rpow_one] at hpow
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hterm1 : (1 + (C' * β)⁻¹) * ((2 + c) * C' * L ^ 2) ^ (1 / (C' * β + 1)) ≤
      (1 + (β * C)⁻¹) * ((1 + (2 + c) * C * L ^ 2) * ((3 / 2 : ℝ) * (1 + (β * C)⁻¹))) := by
    rw [hrpow_split]
    exact mul_le_mul hinv_le
      (mul_le_mul hA_rpow_le hγ_rpow_le (by positivity) (by positivity))
      (by positivity) (by positivity)
  have hterm2 :
      ((1 + (C' * β)⁻¹) * ((2 + c) * C' * L ^ 2) ^ (1 / (C' * β + 1)) / (n : ℝ)) *
        (Real.exp 1 * (T : ℝ)) ^ (C' * β / (C' * β + 1)) ≤
      ((1 + (β * C)⁻¹) * ((1 + (2 + c) * C * L ^ 2) * ((3 / 2 : ℝ) * (1 + (β * C)⁻¹))) /
        (n : ℝ)) * (Real.exp 1 * (T : ℝ)) :=
    mul_le_mul (div_le_div_of_nonneg_right hterm1 hn_pos.le) heT_rpow_le (by positivity)
      (by positivity)
  refine hbase.trans (hterm2.trans_eq ?_)
  ring

/-- **Canonical Trajectory-Measure Specialization of Corollary 1:**
instantiates `corollary1_dimensional_free` on `zossTrajectoryMeasure T n d K`. -/
theorem corollary1_canonical {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    [IsProbabilityMeasure D] {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (hf_bound : ∀ w z, 0 ≤ f w z ∧ f w z ≤ 1) {β L μ_sm C c : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) (hc : 0 < c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / (t : ℝ))
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod (zossTrajectoryMeasure T n d K)).prod D) D f
        (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀
          (fun t ↦ zossTrajIndex hn t p.1.2)
          (fun t k ↦ zossTrajDir t k p.1.2) T)| ≤
      ((1 + (β * C)⁻¹) ^ 2 * (1 + (2 + c) * C * L ^ 2)) *
        (3 * (T : ℝ) * Real.exp 1 / (2 * (n : ℝ))) := by
  have hprobP : IsProbabilityMeasure (zossTrajectoryMeasure T n d K) :=
    isProbabilityMeasure_zossTrajectoryMeasure hn
  exact corollary1_dimensional_free hd hn hK hT hf_meas hf_bound hβ hL_nn hL hsmooth hC hc hμ_pos
    hμ_le hα_nn hα_le w₀ (fun t ↦ measurable_zossTrajIndex hn t)
    (fun t k ↦ measurable_zossTrajDir t k) (iIndepFun_zossTrajStep hn)
    (fun t ht ↦ indepFun_zossTrajIndex_zossTrajDir hn ht) (fun t ht ↦ iIndepFun_zossTrajDir hn ht)
    (fun t ht ↦ hasLaw_zossTrajIndex hn ht) (fun t ht k ↦ hasLaw_zossTrajDir hn ht k)

end CorollaryOne

/-! ### Section 2: Unbounded Loss Generalization Bounds (Theorems 2 and 3) -/

section UnboundedGeneralization

private lemma sum_Icc_const_thr_le {d K T n : ℕ} {α : ℕ → ℝ} {β α_eff : ℝ}
    (hn : 1 ≤ n) (hβ : 0 < β) (hα_eff_nn : 0 ≤ α_eff)
    (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_eff_le : ∀ t ∈ Finset.Icc 1 T, α t * gammaKd d K ≤ α_eff) :
    gammaKd d K * ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
      (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) ≤
      ∑ _t ∈ Finset.Icc 1 T, α_eff * ∏ _j ∈ Finset.Icc (_t + 1) T, (1 + α_eff * β) := by
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one (one_le_gammaKd d K)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have h1n : 1 - 1 / (n : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  have hprod_le : ∏ j ∈ Finset.Icc (t + 1) T,
        (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) ≤
      ∏ _j ∈ Finset.Icc (t + 1) T, (1 + α_eff * β) := by
    refine prod_Icc_le_prod_Icc
      (fun j hj ↦ one_add_zoss_factor_nonneg hn hβ.le
        (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj)))
      fun j hj ↦ ?_
    have hj1 : j ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) hj
    have h2 : (β * α j * gammaKd d K) * (1 - 1 / (n : ℝ)) ≤ β * α j * gammaKd d K :=
      mul_le_of_le_one_right (mul_nonneg (mul_nonneg hβ.le (hα_nn j hj1)) hγ_pos.le) h1n
    have h3 : β * α j * gammaKd d K ≤ α_eff * β := by
      have h := mul_le_mul_of_nonneg_left (hα_eff_le j hj1) hβ.le
      linarith [h]
    linarith
  have hmul := mul_le_mul (hα_eff_le t ht) hprod_le
    (Finset.prod_nonneg fun j hj ↦ one_add_zoss_factor_nonneg hn hβ.le
      (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj)))
    hα_eff_nn
  exact hmul.trans_eq' (by ring)

/-- **Unbounded Loss | Constant Stepsize, Logarithmic Regime (Theorem 2, Case 1 — Nonconvex):**
for possibly unbounded `L`-Lipschitz (`0 ≤ L`) and `β`-smooth (`0 < β`) losses `f` with
`Integrable (fun z ↦ f w₀ z) D`, stepsizes `0 ≤ α t ≤ Real.log (1 + C * β) / (T * β * Γ_K^d)`
(`0 < C`), and smoothing parameter `0 < μ_sm ≤ c * L * Γ_K^d / (n * β * (3 + d)^{3/2})` (`0 < c`),
the expected generalization error satisfies `|ε_gen| ≤ (2 + c) * C * L² / n`. -/
theorem theorem2_nonconvex_unbounded_constant_log {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {β L μ_sm C c : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) (hc : 0 < c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T,
      α t ≤ Real.log (1 + C * β) / ((T : ℝ) * β * gammaKd d K))
    {I : ℕ → Ω → Fin n} {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hI_meas : ∀ t : ℕ, Measurable (I t)) (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc 1 T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc 1 T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
      (2 + c) * C * L ^ 2 / (n : ℝ) := by
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one (one_le_gammaKd d K)
  let α_eff : ℝ := Real.log (1 + C * β) / ((T : ℝ) * β)
  have hα_eff_nn : 0 ≤ α_eff := by
    have hlog : 0 ≤ Real.log (1 + C * β) := Real.log_nonneg (by linarith [mul_pos hC hβ])
    exact div_nonneg hlog (by positivity)
  have hα_eff_le : ∀ t ∈ Finset.Icc 1 T, α t * gammaKd d K ≤ α_eff := fun t ht ↦ by
    have h := mul_le_mul_of_nonneg_right (hα_le t ht) hγ_pos.le
    refine h.trans_eq ?_
    dsimp only [α_eff]
    field_simp
  have hlog : ∑ _t ∈ Finset.Icc 1 T, α_eff * ∏ _j ∈ Finset.Icc (_t + 1) T, (1 + α_eff * β) ≤ C := by
    have h := Optimization.sum_const_prod_one_add_le_log_of_pos (B := 1) hT zero_le_one hβ hC
      hα_eff_nn le_rfl
    simpa only [one_mul] using h
  have hsum_le := (sum_Icc_const_thr_le hn hβ hα_eff_nn hα_nn hα_eff_le).trans hlog
  exact (zoss_nonconvex_uncond_sum_generalization_le hd hn hK hf_meas w₀ hf₀_int hβ hL_nn
    hL hsmooth hc.le hμ_pos hμ_le hα_nn hI_meas hU_meas hstep_indep hIU_indep hUk_indep hI_law
    hU_law hsum_le).trans_eq (by ring)

/-- **Unbounded Loss | Constant Stepsize, Logarithmic Regime (Theorem 2, Case 1 — Convex):**
for possibly unbounded convex, `L`-Lipschitz (`0 ≤ L`), and `β`-smooth (`0 < β`) losses `f` with
`Integrable (fun z ↦ f w₀ z) D`, stepsizes
`0 ≤ α t ≤ min (Real.log (1 + C * β * (1 - 1 / Γ_K^d)) / (T * β * (Γ_K^d - 1))) (2 / β)` (`0 < C`),
and smoothing parameter `0 < μ_sm ≤ c * L * Γ_K^d / (n * β * (3 + d)^{3/2})` (`0 < c`), the expected
generalization error satisfies `|ε_gen| ≤ (2 + c) * C * L² / n`. -/
theorem theorem2_convex_unbounded_constant_log {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun w ↦ f w z))
    {β L μ_sm C c : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) (hc : 0 < c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤
      min (Real.log (1 + C * β * (1 - 1 / gammaKd d K)) / ((T : ℝ) * β * (gammaKd d K - 1)))
        (2 / β))
    {I : ℕ → Ω → Fin n} {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hI_meas : ∀ t : ℕ, Measurable (I t)) (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc 1 T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc 1 T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
      (2 + c) * C * L ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hγ_ge : 1 ≤ gammaKd d K := one_le_gammaKd d K
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one hγ_ge
  let q_sq : ℝ := Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))
  have hq_sq_pos : 0 < q_sq := by
    have hd3 : (1 : ℝ) ≤ 3 * (d : ℝ) - 1 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
      linarith
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
    exact Real.sqrt_pos.2 (div_pos (by linarith) hK_pos)
  have hγ_eq : gammaKd d K = 1 + q_sq := (gammaKd_def d K).trans (add_comm _ 1)
  have hγ_gt1 : 1 < gammaKd d K := by linarith
  have hγ_sub_pos : 0 < gammaKd d K - 1 := sub_pos.2 hγ_gt1
  have h1γ_pos : 0 < 1 - 1 / gammaKd d K := by
    have h : 1 - 1 / gammaKd d K = (gammaKd d K - 1) / gammaKd d K := by field_simp
    rw [h]
    exact div_pos hγ_sub_pos hγ_pos
  have hq_eq_mul : q_sq = gammaKd d K * (1 - 1 / gammaKd d K) := by
    rw [hγ_eq]
    field_simp
    ring
  have hαβ : ∀ t ∈ Finset.Icc (0 + 1) T, α t * β ≤ 2 := fun t ht ↦ by
    have ht1 : t ∈ Finset.Icc 1 T := by simpa using ht
    exact (le_div_iff₀ hβ).1 ((hα_le t ht1).trans (min_le_right _ _))
  let r_eff : ℝ := β * (1 - 1 / gammaKd d K)
  have hr_eff_pos : 0 < r_eff := mul_pos hβ h1γ_pos
  let α_eff : ℝ := Real.log (1 + C * β * (1 - 1 / gammaKd d K)) /
    ((T : ℝ) * β * (gammaKd d K - 1)) * gammaKd d K
  have hα_eff_nn : 0 ≤ α_eff := by
    have hlog : 0 ≤ Real.log (1 + C * β * (1 - 1 / gammaKd d K)) :=
      Real.log_nonneg (by linarith [mul_pos (mul_pos hC hβ) h1γ_pos])
    exact mul_nonneg (div_nonneg hlog (by positivity)) hγ_pos.le
  let B_stab : ℝ := (2 + c) * C * L / (n : ℝ)
  have h_stab : ∀ S S' : Fin n → Z, ∀ iStar : Fin n, differInOneEntry S S' iStar →
      ∫ ω, ‖zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T -
          zossIterate f K μ_sm α S' w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T‖ ∂P ≤
        B_stab := by
    intro S S' iStar hdiff
    have hcond := lemma6_zoss_stability_convex hd hn hK (Nat.zero_le T) hconv hsmooth hL_nn hL
      hμ_pos (fun t ht ↦ hα_nn t (by simpa using ht)) hαβ hdiff w₀ hI_meas hU_meas hstep_indep
      (fun t ht ↦ hIU_indep t (by simpa using ht))
      (fun t ht ↦ hUk_indep t (by simpa using ht))
      (fun t ht ↦ hI_law t (by simpa using ht)) hU_law
    rw [cond_eventDeltaZero_zero] at hcond
    have hC₀_le := zossBCoef_le hn_pos hβ (by positivity) hμ_le
    have hB_nn : 0 ≤ (2 + c) * L / (n : ℝ) := by positivity
    have hterm_le : ∀ t ∈ Finset.Icc 1 T,
        gammaKd d K * (α t * ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)))) ≤
        α_eff * ∏ _j ∈ Finset.Icc (t + 1) T, (1 + α_eff * r_eff) := by
      intro t ht
      have hα_thr : α t * gammaKd d K ≤ α_eff := by
        dsimp only [α_eff]
        exact mul_le_mul_of_nonneg_right ((hα_le t ht).trans (min_le_left _ _)) hγ_pos.le
      have hprod_le :
          ∏ j ∈ Finset.Icc (t + 1) T,
            (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) ≤
          ∏ _j ∈ Finset.Icc (t + 1) T, (1 + α_eff * r_eff) := by
        refine prod_Icc_le_prod_Icc
          (fun j hj ↦ one_add_mul_sqrt_nonneg hβ.le
            (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj)))
          fun j hj ↦ ?_
        have hj1 : j ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) hj
        have hαj_thr : α j * gammaKd d K ≤ α_eff :=
          mul_le_mul_of_nonneg_right ((hα_le j hj1).trans (min_le_left _ _)) hγ_pos.le
        have hsq_eq : Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) =
            gammaKd d K * (1 - 1 / gammaKd d K) := hq_eq_mul
        have hmul_eq : β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) =
            (α j * gammaKd d K) * r_eff := by
          dsimp only [r_eff]
          rw [hsq_eq]
          ring
        have hmul_le : (α j * gammaKd d K) * r_eff ≤ α_eff * r_eff :=
          mul_le_mul_of_nonneg_right hαj_thr hr_eff_pos.le
        linarith
      have hmul := mul_le_mul hα_thr hprod_le
        (Finset.prod_nonneg fun j hj ↦
          one_add_mul_sqrt_nonneg hβ.le (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj)))
        hα_eff_nn
      exact hmul.trans_eq' (by ring)
    have hsum_le :
        (2 + c) * L * gammaKd d K / (n : ℝ) * ∑ t ∈ Finset.Icc 1 T,
          α t * ∏ j ∈ Finset.Icc (t + 1) T,
            (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) ≤
        ((2 + c) * L / (n : ℝ)) * ∑ _t ∈ Finset.Icc 1 T,
          α_eff * ∏ _j ∈ Finset.Icc (_t + 1) T, (1 + α_eff * r_eff) := by
      have h1 : gammaKd d K * ∑ t ∈ Finset.Icc 1 T,
            α t * ∏ j ∈ Finset.Icc (t + 1) T,
              (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) ≤
          ∑ _t ∈ Finset.Icc 1 T, α_eff * ∏ _j ∈ Finset.Icc (_t + 1) T, (1 + α_eff * r_eff) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm_le
      have h2 := mul_le_mul_of_nonneg_left h1 hB_nn
      exact h2.trans_eq' (by ring)
    have hα_eff_bound : α_eff ≤ Real.log (1 + C * r_eff) / ((T : ℝ) * r_eff) := by
      dsimp only [α_eff, r_eff]
      refine le_of_eq ?_
      field_simp
    have hlog := Optimization.sum_const_prod_one_add_le_log_of_pos hT hB_nn
      hr_eff_pos hC hα_eff_nn hα_eff_bound
    have h0 :
        ((2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) *
          ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
            (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) ≤
        ((2 + c) * L * gammaKd d K / (n : ℝ)) *
          ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
            (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) :=
      mul_le_mul_of_nonneg_right hC₀_le (Finset.sum_nonneg fun t ht ↦
        mul_nonneg (hα_nn t ht) (Finset.prod_nonneg fun j hj ↦
          one_add_mul_sqrt_nonneg hβ.le (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj))))
    exact (hcond.trans (h0.trans (hsum_le.trans hlog))).trans_eq (by dsimp only [B_stab]; ring)
  have hgen := expected_lipschitz_generalization_le hn T hf_meas hL_nn hL hμ_pos α w₀ hf₀_int
    hI_meas hU_meas hU_law B_stab h_stab
  exact hgen.trans_eq (by dsimp only [B_stab]; ring)

/-- **Unbounded Loss | Constant Stepsize, Exponential Regime (Theorem 2, Case 2):**
for possibly unbounded `L`-Lipschitz (`0 ≤ L`) and `β`-smooth (`0 < β`) losses `f` with
`Integrable (fun z ↦ f w₀ z) D`, stepsizes `0 ≤ α t ≤ C / (T * Γ_K^d)` (`0 < C`), and smoothing
parameter `0 < μ_sm ≤ c * L * Γ_K^d / (n * β * (3 + d)^{3/2})` (`0 < c`), the expected
generalization error satisfies `|ε_gen| ≤ L² * (2 + c) * (Real.exp (C * β) - 1) / (n * β)`. -/
theorem theorem2_nonconvex_unbounded_constant_exp {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {β L μ_sm C c : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) (hc : 0 < c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / ((T : ℝ) * gammaKd d K))
    {I : ℕ → Ω → Fin n} {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hI_meas : ∀ t : ℕ, Measurable (I t)) (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc 1 T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc 1 T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
      L ^ 2 * (2 + c) * (Real.exp (C * β) - 1) / ((n : ℝ) * β) := by
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one (one_le_gammaKd d K)
  let α_eff : ℝ := C / (T : ℝ)
  have hα_eff_nn : 0 ≤ α_eff := by positivity
  have hα_eff_le : ∀ t ∈ Finset.Icc 1 T, α t * gammaKd d K ≤ α_eff := fun t ht ↦ by
    have h := mul_le_mul_of_nonneg_right (hα_le t ht) hγ_pos.le
    refine h.trans_eq ?_
    dsimp only [α_eff]
    field_simp
  have hsum_le := (sum_Icc_const_thr_le hn hβ hα_eff_nn hα_nn hα_eff_le).trans
    (Optimization.sum_const_prod_one_add_le_exp_sub_one hT hβ hα_eff_nn le_rfl)
  have hgen := zoss_nonconvex_uncond_sum_generalization_le (P := P) (D := D) hd hn hK hf_meas w₀
    hf₀_int hβ hL_nn hL hsmooth hc.le hμ_pos hμ_le hα_nn hI_meas hU_meas hstep_indep hIU_indep
    hUk_indep hI_law hU_law hsum_le
  exact hgen.trans_eq (by field_simp)

/-- **Unbounded Loss | Constant Stepsize (Unified Theorem 2):**
combines both items of Eq. (25)–(26) of `arXiv:2202.06880v2` into a single compound statement. -/
theorem theorem2_unbounded_constant {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure D]
    {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {β L μ_sm C c : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) (hc : 0 < c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    {I : ℕ → Ω → Fin n} {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hI_meas : ∀ t : ℕ, Measurable (I t)) (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc 1 T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc 1 T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    (((∀ z : Z, ConvexOn ℝ Set.univ (fun w ↦ f w z)) ∧
        ∀ t ∈ Finset.Icc 1 T, α t ≤
          min (Real.log (1 + C * β * (1 - 1 / gammaKd d K)) / ((T : ℝ) * β * (gammaKd d K - 1)))
            (2 / β)) ∨
      (∀ t ∈ Finset.Icc 1 T, α t ≤ Real.log (1 + C * β) / ((T : ℝ) * β * gammaKd d K)) →
      |generalizationError
          (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
          (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
        (2 + c) * C * L ^ 2 / (n : ℝ)) ∧
    ((∀ t ∈ Finset.Icc 1 T, α t ≤ C / ((T : ℝ) * gammaKd d K)) →
      |generalizationError
          (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
          (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
        L ^ 2 * (2 + c) * (Real.exp (C * β) - 1) / ((n : ℝ) * β)) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨hconv, hα_c⟩ | hα_nc)
    · exact theorem2_convex_unbounded_constant_log hd hn hK hT hf_meas w₀ hf₀_int hconv
        hβ hL_nn hL hsmooth hC hc hμ_pos hμ_le hα_nn hα_c hI_meas hU_meas hstep_indep hIU_indep
        hUk_indep hI_law hU_law
    · exact theorem2_nonconvex_unbounded_constant_log hd hn hK hT hf_meas w₀ hf₀_int hβ hL_nn hL
        hsmooth hC hc hμ_pos hμ_le hα_nn hα_nc hI_meas hU_meas hstep_indep hIU_indep hUk_indep
        hI_law hU_law
  · exact fun hα_e ↦ theorem2_nonconvex_unbounded_constant_exp hd hn hK hT hf_meas w₀ hf₀_int
      hβ hL_nn hL hsmooth hC hc hμ_pos hμ_le hα_nn hα_e hI_meas hU_meas hstep_indep hIU_indep
      hUk_indep hI_law hU_law

/-- **Unbounded Loss | Decreasing Stepsize (Theorem 3):**
for possibly unbounded `L`-Lipschitz (`0 ≤ L`) and `β`-smooth (`0 < β`) losses `f` with
`Integrable (fun z ↦ f w₀ z) D`, stepsizes `0 ≤ α t ≤ C / (t * Γ_K^d)` (`0 < C`), and smoothing
parameter `0 < μ_sm ≤ c * L * Γ_K^d / (n * β * (3 + d)^{3/2})` (`0 < c`), the expected
generalization error satisfies
`|ε_gen| ≤ ((2 + c) L² (e T)^{C β} / n) * min (C + β⁻¹) (C log (e T))`. -/
theorem theorem3_unbounded_decreasing {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure D]
    {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {β L μ_sm C c : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) (hc : 0 < c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / ((t : ℝ) * gammaKd d K))
    {I : ℕ → Ω → Fin n} {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hI_meas : ∀ t : ℕ, Measurable (I t)) (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc 1 T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc 1 T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
      ((2 + c) * L ^ 2 * (Real.exp 1 * (T : ℝ)) ^ (C * β) / (n : ℝ)) *
        min (C + β⁻¹) (C * Real.log (Real.exp 1 * (T : ℝ))) := by
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one (one_le_gammaKd d K)
  have hsum_le : gammaKd d K * ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
        (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) ≤
      (Real.exp 1 * (T : ℝ)) ^ (C * β) * min (C + β⁻¹) (C * Real.log (Real.exp 1 * (T : ℝ))) := by
    refine le_trans ?_ (Optimization.sum_decreasing_prod_le_min hT hC hβ)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 (Finset.mem_Icc.1 ht).1
    have hαt : gammaKd d K * α t ≤ C / (t : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (hα_le t ht) hγ_pos.le
      exact h.trans_eq (by field_simp)
    have hprod_le : ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) ≤
        ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ)) := by
      refine prod_Icc_le_prod_Icc
        (fun j hj ↦ one_add_zoss_factor_nonneg hn hβ.le
          (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj)))
        fun j hj ↦ ?_
      have hj1 : j ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 (Finset.mem_Icc.1 hj1).1
      have h1 : β * α j * gammaKd d K ≤ (C * β) / (j : ℝ) := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hα_le j hj1) hβ.le)
          hγ_pos.le
        exact h.trans_eq (by field_simp)
      have h1n : 1 - 1 / (n : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
      have h2 : (β * α j * gammaKd d K) * (1 - 1 / (n : ℝ)) ≤ β * α j * gammaKd d K :=
        mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg hβ.le (hα_nn j hj1)) hγ_pos.le) h1n
      linarith
    have hmul := mul_le_mul hαt hprod_le
      (Finset.prod_nonneg fun j hj ↦ one_add_zoss_factor_nonneg hn hβ.le
        (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj)))
      (by positivity)
    exact hmul.trans_eq' (by ring)
  have hgen := zoss_nonconvex_uncond_sum_generalization_le hd hn hK hf_meas w₀ hf₀_int hβ hL_nn
    hL hsmooth hc.le hμ_pos hμ_le hα_nn hI_meas hU_meas hstep_indep hIU_indep hUk_indep hI_law
    hU_law hsum_le
  exact hgen.trans_eq (by ring)

/-- **Canonical Trajectory-Measure Specialization of Theorem 3:**
instantiates `theorem3_unbounded_decreasing` on `zossTrajectoryMeasure T n d K`. -/
theorem theorem3_canonical {Z : Type*} [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D]
    {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {β L μ_sm C c : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) (hc : 0 < c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / ((t : ℝ) * gammaKd d K)) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod (zossTrajectoryMeasure T n d K)).prod D) D f
        (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀
          (fun t ↦ zossTrajIndex hn t p.1.2)
          (fun t k ↦ zossTrajDir t k p.1.2) T)| ≤
      ((2 + c) * L ^ 2 * (Real.exp 1 * (T : ℝ)) ^ (C * β) / (n : ℝ)) *
        min (C + β⁻¹) (C * Real.log (Real.exp 1 * (T : ℝ))) := by
  have hprobP : IsProbabilityMeasure (zossTrajectoryMeasure T n d K) :=
    isProbabilityMeasure_zossTrajectoryMeasure hn
  exact theorem3_unbounded_decreasing hd hn hK hT hf_meas w₀ hf₀_int hβ hL_nn hL hsmooth hC hc
    hμ_pos hμ_le hα_nn hα_le (fun t ↦ measurable_zossTrajIndex hn t)
    (fun t k ↦ measurable_zossTrajDir t k) (iIndepFun_zossTrajStep hn)
    (fun t ht ↦ indepFun_zossTrajIndex_zossTrajDir hn ht) (fun t ht ↦ iIndepFun_zossTrajDir hn ht)
    (fun t ht ↦ hasLaw_zossTrajIndex hn ht) (fun t ht k ↦ hasLaw_zossTrajDir hn ht k)

end UnboundedGeneralization

/-! ### Section 3: Convex Bounded Loss Time-Splitting Generalization (via Lemma 6) -/

section ConvexBoundedGeneralization

/-- **Convex Bounded Loss with Decreasing Stepsize (via Lemma 6):**
for convex, `[0, 1]`-bounded, `L`-Lipschitz (`0 ≤ L`), and `β`-smooth (`0 < β`) losses `f`,
stepsizes `0 ≤ α t ≤ C / t` with `α t * β ≤ 2` (`0 < C`), and smoothing parameter
`0 < μ_sm ≤ c * L * Γ_K^d / (n * β * (3 + d)^{3/2})` (`0 < c`), letting
`q_c = C * β * √((3 d - 1) / K)` and `A_c = (2 + c) * C * L² * Γ_K^d`, the expected
generalization error of `T`-step single-query ZoSS satisfies the tighter convex time-split
generalization bound. -/
theorem theorem_convex_bounded_decreasing {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d n K T : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (hf_bound : ∀ w z, 0 ≤ f w z ∧ f w z ≤ 1)
    (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun w ↦ f w z))
    {β L μ_sm C c : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) (hc : 0 < c) (hμ_pos : 0 < μ_sm)
    (hμ_le : μ_sm ≤ c * L * gammaKd d K / ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / (t : ℝ))
    (hαβ : ∀ t ∈ Finset.Icc 1 T, α t * β ≤ 2)
    (w₀ : EuclideanSpace ℝ (Fin d)) {I : ℕ → Ω → Fin n}
    {U : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)} (hI_meas : ∀ t : ℕ, Measurable (I t))
    (hU_meas : ∀ t : ℕ, ∀ k : Fin K, Measurable (U t k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (I t ω, fun k ↦ U t k ω)) P)
    (hIU_indep : ∀ t ∈ Finset.Icc 1 T, IndepFun (I t) (fun ω (k : Fin K) ↦ U t k ω) P)
    (hUk_indep : ∀ t ∈ Finset.Icc 1 T, iIndepFun (fun (k : Fin K) ω ↦ U t k ω) P)
    (hI_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (I t) (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ k : Fin K,
      HasLaw (U t k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossIterate f K μ_sm α p.1.1 w₀ (fun t ↦ I t p.1.2) (fun t k ↦ U t k p.1.2) T)| ≤
      (1 / (n : ℝ)) * max
        (((2 + c) * C * L ^ 2 * gammaKd d K) ^
            (1 / (C * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) + 1)) *
          (Real.exp 1 * (T : ℝ)) ^
            ((C * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) /
              (C * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) + 1)))
        ((1 + 1 / (C * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)))) *
          ((2 + c) * C * L ^ 2 * gammaKd d K) ^
            (1 / (C * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) + 1)) *
          (Real.exp 1 * (T : ℝ)) ^
            ((C * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) /
              (C * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) + 1)) -
          (((2 + c) * C * L ^ 2 * gammaKd d K) /
            (C * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)))) *
            Real.exp (C * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hd3 : (1 : ℝ) ≤ 3 * (d : ℝ) - 1 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
    linarith
  have hsq_pos : 0 < Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) :=
    Real.sqrt_pos.2 (div_pos (by linarith) hK_pos)
  let q_c : ℝ := C * β * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))
  let A_c : ℝ := (2 + c) * C * L ^ 2 * gammaKd d K
  have hq_pos : 0 < q_c := mul_pos (mul_pos hC hβ) hsq_pos
  have hγ_ge : 1 ≤ gammaKd d K := one_le_gammaKd d K
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one hγ_ge
  have hA_nn : 0 ≤ A_c := by positivity
  obtain ⟨t₀, ht₀, ht₀_bound⟩ :=
    Optimization.exists_time_split_le_max_generalization_bound hT hn hq_pos hA_nn
  let B_cond : ℝ := ((2 * L / (n : ℝ)) * gammaKd d K +
      μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) *
    ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
      (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)))
  have h_cond_stab : ∀ S S' : Fin n → Z, ∀ iStar : Fin n, differInOneEntry S S' iStar →
      ∫ ω, ‖zossIterate f K μ_sm α S w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T -
          zossIterate f K μ_sm α S' w₀ (fun t ↦ I t ω) (fun t k ↦ U t k ω) T‖
          ∂(P[|eventDeltaZero T t₀ iStar I]) ≤ B_cond := fun S S' iStar hdiff ↦
    lemma6_zoss_stability_convex hd hn hK ht₀ hconv hsmooth hL_nn hL hμ_pos
      (fun t ht ↦ hα_nn t (Finset.Icc_subset_Icc_left (by omega) ht))
      (fun t ht ↦ hαβ t (Finset.Icc_subset_Icc_left (by omega) ht))
      hdiff w₀ hI_meas hU_meas hstep_indep
      (fun t ht ↦ hIU_indep t (Finset.Icc_subset_Icc_left (by omega) ht))
      (fun t ht ↦ hUk_indep t (Finset.Icc_subset_Icc_left (by omega) ht))
      (fun t ht ↦ hI_law t (Finset.Icc_subset_Icc_left (by omega) ht)) hU_law
  have hgen := expected_eventDeltaZero_split_le (P := P) (D := D) hn ht₀ hf_meas hf_bound hL_nn
    hL hμ_pos α w₀ hI_meas hU_meas (hstep_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst))
    hI_law hU_law B_cond h_cond_stab
  have hC₀_le := zossBCoef_le hn_pos hβ (by positivity) hμ_le
  have hsum_le : ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
        (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) ≤
      C * ∑ t ∈ Finset.Icc (t₀ + 1) T,
        (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + q_c / (j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht1 : t ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) ht
    have hαt : α t ≤ C * (1 / (t : ℝ)) := (hα_le t ht1).trans_eq (by ring)
    have hprod_le : ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) ≤
        ∏ j ∈ Finset.Icc (t + 1) T, (1 + q_c / (j : ℝ)) := by
      refine prod_Icc_le_prod_Icc
        (fun j hj ↦ one_add_mul_sqrt_nonneg hβ.le
          (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj)))
        fun j hj ↦ ?_
      have hj1 : j ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 (Finset.mem_Icc.1 hj1).1
      have h1 : β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) ≤ q_c / (j : ℝ) := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hα_le j hj1) hβ.le)
          hsq_pos.le
        refine h.trans_eq ?_
        dsimp only [q_c]
        field_simp
      linarith
    have hmul := mul_le_mul hαt hprod_le
      (Finset.prod_nonneg fun j hj ↦
        one_add_mul_sqrt_nonneg hβ.le (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj)))
      (by positivity)
    exact hmul.trans_eq (by ring)
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
      (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) :=
    Finset.sum_nonneg fun t ht ↦ mul_nonneg
      (hα_nn t (Finset.Icc_subset_Icc_left (by omega) ht))
      (Finset.prod_nonneg fun j hj ↦
        one_add_mul_sqrt_nonneg hβ.le (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj)))
  have hB_le : B_cond ≤ ((2 + c) * L * gammaKd d K / (n : ℝ)) *
      (C * ∑ t ∈ Finset.Icc (t₀ + 1) T,
        (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + q_c / (j : ℝ))) :=
    mul_le_mul hC₀_le hsum_le hsum_nn (by positivity)
  have hLB : L * B_cond ≤ (A_c / (n : ℝ)) *
      ∑ t ∈ Finset.Icc (t₀ + 1) T,
        (1 / (t : ℝ)) * ∏ j ∈ Finset.Icc (t + 1) T, (1 + q_c / (j : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hB_le hL_nn).trans_eq ?_
    dsimp only [A_c]
    ring
  exact hgen.trans ((add_le_add_right hLB _).trans ht₀_bound)

end ConvexBoundedGeneralization

end Papers.arxiv_2202_06880
