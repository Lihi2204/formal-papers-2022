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

public import Papers.arxiv_2202_06880.MiniBatchZoSS

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Mini-Batch Zeroth-Order Stochastic Search: Unconditional Stability and Generalization

Formalization of the unconditional stability and generalization theorems for mini-batch ZoSS
(both without-replacement `Fin m ↪ Fin n` and with-replacement `Fin m → Fin n` mini-batch
sampling) from Nikolakakis, Haddadpour, Kalogerias, and Karbasi,
*Black-Box Generalization: Stability of Zeroth-Order Learning* (`arXiv:2202.06880v1`):

- **Unconditional mini-batch stability (`t₀ = 0`)**: `theorem5_minibatch_uncond_stability`,
  showing that for any batch size `m ≥ 1` and smoothing parameter
  `μ_sm ≤ c L Γ_K^d / (n β (3 + d)^{3/2})`, the uniform `L¹` parameter stability bound matches
  the single-query bound `((2 + c) L Γ_K^d / n) ∑ α_t ∏ (1 + β α_j Γ_K^d (1-1/n))`,
  completely independent of mini-batch size `m`.
- **Joint measurability & product-space Fubini generalization bridge**:
  `measurable_zossMiniBatchIterate_prod` and `minibatch_expected_lipschitz_generalization_le`.
- **Mini-batch ZoSS Generalization Theorems (Theorem 4 / )**:
  - **Without-replacement uniform mini-batch sampling (`Fin m ↪ Fin n`, `1 ≤ m ≤ n`)**:
    `theorem4_minibatch_withoutReplacement_constant_log`,
    `theorem4_minibatch_withoutReplacement_convex_constant_log`,
    `theorem4_minibatch_withoutReplacement_constant_exp`, and
    `theorem4_minibatch_withoutReplacement_decreasing`.
  - **With-replacement uniform mini-batch sampling (`Fin m → Fin n`, any `1 ≤ m`)**:
    `theorem4_minibatch_withReplacement_constant_log`,
    `theorem4_minibatch_withReplacement_convex_constant_log`,
    `theorem4_minibatch_withReplacement_constant_exp`, and
    `theorem4_minibatch_withReplacement_decreasing`.

## Source correspondence

- Unconditional mini-batch stability ( &
  ):
  `theorem5_minibatch_uncond_stability`.
- Mini-batch ZoSS generalization theorem ( unnumbered Theorem &
  Appendix E):
  `theorem4_minibatch_withoutReplacement_constant_log`,
  `theorem4_minibatch_withoutReplacement_convex_constant_log`,
  `theorem4_minibatch_withoutReplacement_constant_exp`,
  `theorem4_minibatch_withoutReplacement_decreasing`,
  `theorem4_minibatch_withReplacement_constant_log`,
  `theorem4_minibatch_withReplacement_convex_constant_log`,
  `theorem4_minibatch_withReplacement_constant_exp`,
  `theorem4_minibatch_withReplacement_decreasing`.

## Formalization Notes

None for mini-batch ZoSS generalization theorems in this file.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set PaperLib
open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2202_06880

/-! ### Section 1: Unconditional Mini-Batch ZoSS Stability and Product Generalization Bridge -/

section MiniBatchGeneralizationBridge

private lemma measurable_sum_univ {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [AddCommMonoid E] [MeasurableAdd₂ E] {ι : Type*} [Fintype ι] {f : ι → X → E}
    (hf : ∀ i : ι, Measurable (f i)) :
    Measurable (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hfin : ∀ s : Finset ι, Measurable (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [measurable_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hfin Finset.univ

private lemma measurable_replaceCoord_prod_mb {Z : Type*} [MeasurableSpace Z] {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} (i : Fin n) :
    Measurable (fun p : ((Fin n → Z) × Ω) × Z ↦
      (Optimization.replaceCoord p.1.1 i p.2, p.1.2)) := by
  have hfst : Measurable (fun p : ((Fin n → Z) × Ω) × Z ↦
      Optimization.replaceCoord p.1.1 i p.2) := by
    refine measurable_pi_iff.2 fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      have heq : (fun p : ((Fin n → Z) × Ω) × Z ↦ Optimization.replaceCoord p.1.1 j p.2 j) =
          Prod.snd := by
        ext p; simp [Optimization.replaceCoord_apply]
      rw [heq]; exact measurable_snd
    · have heq : (fun p : ((Fin n → Z) × Ω) × Z ↦ Optimization.replaceCoord p.1.1 i p.2 j) =
          fun p ↦ p.1.1 j := by
        ext p; simp [Optimization.replaceCoord_apply, Function.update_of_ne hj]
      rw [heq]; exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
  exact hfst.prodMk (measurable_snd.comp measurable_fst)

private lemma integrable_sum_univ_mb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ι : Type*}
    [Fintype ι] {φ : ι → Ω → ℝ} (hφ : ∀ i : ι, Integrable (φ i) P) :
    Integrable (fun ω ↦ ∑ i : ι, φ i ω) P := by
  classical
  have hfin : ∀ s : Finset ι, Integrable (fun ω ↦ ∑ i ∈ s, φ i ω) P := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact integrable_zero Ω ℝ P
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hφ a).add ih
  exact hfin Finset.univ

private lemma zossDir_norm_le_of_lipschitz {d K : ℕ} {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L μ_sm : ℝ}
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (w : EuclideanSpace ℝ (Fin d)) (z : Z)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    ‖zossDir f K μ_sm w z v‖ ≤ (L / (K : ℝ)) * ∑ k : Fin K, ‖v k‖ ^ 2 := by
  rw [zossDir_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ k : Fin K, ((f (w + μ_sm • v k) z - f w z) / μ_sm) • v k‖ ≤
      ∑ k : Fin K, L * ‖v k‖ ^ 2 := by
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hμ]
    have hlip := hL z (w + μ_sm • v k) w
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ.le] at hlip
    have hdiv : |f (w + μ_sm • v k) z - f w z| / μ_sm ≤ L * ‖v k‖ := by
      rw [div_le_iff₀ hμ]; linarith [mul_comm L (μ_sm * ‖v k‖)]
    calc
      (|f (w + μ_sm • v k) z - f w z| / μ_sm) * ‖v k‖
          ≤ (L * ‖v k‖) * ‖v k‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg (v k))
      _ = L * ‖v k‖ ^ 2 := by ring
  calc
    (1 / (K : ℝ)) * ‖∑ k : Fin K, ((f (w + μ_sm • v k) z - f w z) / μ_sm) • v k‖
        ≤ (1 / (K : ℝ)) * ∑ k : Fin K, L * ‖v k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (L / (K : ℝ)) * ∑ k : Fin K, ‖v k‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Joint measurability of `(S, ω) ↦ zossMiniBatchIterate f μ_sm α S w₀ (fun s ↦ coe (J s ω)) ...`
across all `(S, ω) : (Fin n → Z) × Ω`. -/
theorem measurable_zossMiniBatchIterate_prod {Ω Batch Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {d m n K : ℕ} (coe : Batch → Fin m → Fin n)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (μ_sm : ℝ) (α : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    {J : ℕ → Ω → Batch} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ : ∀ t : ℕ, Measurable (fun ω ↦ coe (J t ω)))
    (hU : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k)) (t : ℕ) :
    Measurable (fun q : (Fin n → Z) × Ω ↦
      zossMiniBatchIterate f μ_sm α q.1 w₀
        (fun s ↦ coe (J s q.2)) (fun s i k ↦ U s i k q.2) t) := by
  induction t with
  | zero => simp only [zossMiniBatchIterate_zero]; exact measurable_const
  | succ s ih =>
    simp only [zossMiniBatchIterate_succ, zossMiniBatchStep_apply, zossMiniBatchDir_apply]
    refine ih.sub (((measurable_sum_univ fun i ↦ measurable_sum_univ fun k ↦ ?_).const_smul
      (1 / ((m * K : ℕ) : ℝ))).const_smul (α (s + 1)))
    have hj_prod : Measurable (fun q : (Fin n → Z) × Ω ↦ q.1 (coe (J (s + 1) q.2) i)) := by
      have hcoord : Measurable (fun p : (Fin n → Z) × (Fin m → Fin n) ↦ p.1 (p.2 i)) :=
        measurable_from_prod_countable_left fun σ ↦ measurable_pi_apply (σ i)
      exact hcoord.comp (measurable_fst.prodMk ((hJ (s + 1)).comp measurable_snd))
    have hu_prod : Measurable (fun q : (Fin n → Z) × Ω ↦ U (s + 1) i k q.2) :=
      (hU (s + 1) i k).comp measurable_snd
    have hf1 : Measurable (fun q : (Fin n → Z) × Ω ↦
        f (zossMiniBatchIterate f μ_sm α q.1 w₀
          (fun r ↦ coe (J r q.2)) (fun r a b ↦ U r a b q.2) s +
          μ_sm • U (s + 1) i k q.2) (q.1 (coe (J (s + 1) q.2) i))) :=
      hf.comp ((ih.add (hu_prod.const_smul μ_sm)).prodMk hj_prod)
    have hf2 : Measurable (fun q : (Fin n → Z) × Ω ↦
        f (zossMiniBatchIterate f μ_sm α q.1 w₀
          (fun r ↦ coe (J r q.2)) (fun r a b ↦ U r a b q.2) s)
          (q.1 (coe (J (s + 1) q.2) i))) :=
      hf.comp (ih.prodMk hj_prod)
    exact ((hf1.sub hf2).div_const μ_sm).smul hu_prod

/-- **Unconditional Mini-Batch ZoSS Stability (`t₀ = 0`) with Smoothing Bound:**
for any finite uniform batch space `Batch` (`Nonempty Batch`), slot map
`coe : Batch → Fin m → Fin n` (`1 ≤ m`, `1 ≤ n`), and smoothing
`μ_sm ≤ c L Γ_K^d / (n β (3 + d)^{3/2})`,
`E[‖W_T - W'_T‖] ≤ ((2 + c) L Γ_K^d / n) ∑_{t=1}^T α_t ∏_{j=t+1}^T (1 + β α_j Γ_K^d (1-1/n))`. -/
theorem theorem5_minibatch_uncond_stability {Ω Batch : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype Batch] [Nonempty Batch]
    [MeasurableSpace Batch] [DiscreteMeasurableSpace Batch]
    {Z : Type*} {d m n K T : ℕ} (coe : Batch → Fin m → Fin n)
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n) (hK : 1 ≤ K)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm c : ℝ}
    (hβ : 0 < β) (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm)
    (hμ_ub : μ_sm ≤ c * L * gammaKd d K /
      ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    {α : ℕ → ℝ} (hα : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    {S S' : Fin n → Z} {iStar : Fin n} (hdiff : differInOneEntry S S' iStar)
    (h_mean_hit : (1 / ((Fintype.card Batch : ℕ) : ℝ)) *
      ∑ σ : Batch, (Optimization.batchHitCount (coe σ) iStar : ℝ) = (m : ℝ) / (n : ℝ))
    (w₀ : EuclideanSpace ℝ (Fin d)) {J : ℕ → Ω → Batch}
    {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (fun ω ↦ coe (J t ω)))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (coe (J t ω), fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc 1 T,
      IndepFun (fun ω ↦ coe (J t ω)) (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (fun ω ↦ coe (J t ω))
        ((Measure.uniformOfFinset (Finset.univ : Finset Batch)).map coe) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∫ ω, ‖zossMiniBatchIterate f μ_sm α S w₀ (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T -
        zossMiniBatchIterate f μ_sm α S' w₀ (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T‖
        ∂P ≤
      (((2 + c) * L * gammaKd d K) / (n : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) := by
  have h5 := theorem5_minibatch_zoss_stability coe hd hm hn hK (Nat.zero_le T) hsmooth hL_nn hL
    hμ hα hdiff h_mean_hit w₀ hJ_meas hU_meas hstep_indep hJU_indep hUi_indep hJ_law hU_law
  rw [cond_eventDeltaZeroMiniBatch_zero] at h5
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h1n : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.2 (div_le_one_of_le₀ (Nat.one_le_cast.2 hn) hn_pos.le)
  have hγ_nn : 0 ≤ gammaKd d K := zero_le_one.trans (one_le_gammaKd d K)
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
      (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) :=
    Finset.sum_nonneg fun t ht ↦ mul_nonneg (hα t ht) (Finset.prod_nonneg fun j hj ↦ by
      have hj_mem : j ∈ Finset.Icc 1 T :=
        Finset.Icc_subset_Icc_left (le_trans (Finset.mem_Icc.1 ht).1 (Nat.le_succ t)) hj
      exact add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (mul_nonneg hβ.le (hα j hj_mem)) hγ_nn) h1n))
  have hden_pos : 0 < (n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by positivity
  have hμ_mul : μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) ≤
      c * L * gammaKd d K / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have h1 := (mul_le_mul_of_nonneg_right hμ_ub hden_pos.le).trans_eq
      (div_mul_cancel₀ _ hden_pos.ne')
    linarith [show μ_sm * (n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) =
      μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) by ring]
  have hcoef : (2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) ≤
      ((2 + c) * L * gammaKd d K) / (n : ℝ) := by
    have h2 : (2 * L / (n : ℝ)) * gammaKd d K + c * L * gammaKd d K / (n : ℝ) =
        ((2 + c) * L * gammaKd d K) / (n : ℝ) := by ring
    linarith
  exact h5.trans (mul_le_mul_of_nonneg_right hcoef hsum_nn)

/-- Product-space generalization error bound from an unconditional mini-batch parameter stability
bound `B_stab`. -/
lemma minibatch_expected_lipschitz_generalization_le {Ω Batch Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {d m n K : ℕ} (T : ℕ) (coe : Batch → Fin m → Fin n)
    (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    {L μ_sm : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (α : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    {P : Measure Ω} {D : Measure Z}
    {J : ℕ → Ω → Batch} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (fun ω ↦ coe (J t ω)))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    [IsProbabilityMeasure P] [IsProbabilityMeasure D]
    (B_stab : ℝ)
    (h_stab : ∀ S S' : Fin n → Z, ∀ iStar : Fin n, differInOneEntry S S' iStar →
      ∫ ω, ‖zossMiniBatchIterate f μ_sm α S w₀ (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T -
          zossMiniBatchIterate f μ_sm α S' w₀ (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T‖
          ∂P ≤ B_stab) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossMiniBatchIterate f μ_sm α p.1.1 w₀
          (fun t ↦ coe (J t p.1.2)) (fun t i k ↦ U t i k p.1.2) T)| ≤ L * B_stab := by
  set M : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ D)
  set μ : Measure (((Fin n → Z) × Ω) × Z) := (M.prod P).prod D
  have hM_prob : IsProbabilityMeasure M := inferInstance
  have hMP_prob : IsProbabilityMeasure (M.prod P) := inferInstance
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hPD_prob : IsProbabilityMeasure (P.prod D) := inferInstance
  let Alg : (Fin n → Z) → Ω → EuclideanSpace ℝ (Fin d) :=
    fun S ω ↦ zossMiniBatchIterate f μ_sm α S w₀
      (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T
  have hAlg_meas : Measurable (Function.uncurry Alg) :=
    measurable_zossMiniBatchIterate_prod coe hf_meas μ_sm α w₀ hJ_meas hU_meas T
  let env : Ω → ℝ := fun ω ↦
    ∑ s ∈ Finset.Icc 1 T, (|α s| * L / ((m : ℝ) * (K : ℝ))) *
      ∑ i : Fin m, ∑ k : Fin K, ‖U s i k ω‖ ^ 2
  have hEnv_P : Integrable env P := by
    refine integrable_finsetSum (Finset.Icc 1 T) fun s hs ↦ (integrable_sum_univ_mb P fun i ↦
      integrable_sum_univ_mb P fun k ↦ (hU_law s hs i k).integrable_fun_comp
        (ProbabilityTheory.integrable_norm_pow_stdGaussian 2)).const_mul _
  have hEnv_μ : Integrable (fun p : ((Fin n → Z) × Ω) × Z ↦ env p.1.2) μ :=
    (hEnv_P.comp_snd (μ := M)).comp_fst (ν := D)
  have hAlg_bound : ∀ (S : Fin n → Z) (ω : Ω), ‖Alg S ω - w₀‖ ≤ env ω := by
    intro S ω
    have hprefix : ∀ r : ℕ,
        ‖zossMiniBatchIterate f μ_sm α S w₀ (fun s ↦ coe (J s ω)) (fun s i k ↦ U s i k ω) r -
            w₀‖ ≤
          ∑ s ∈ Finset.Icc 1 r, (|α s| * L / ((m : ℝ) * (K : ℝ))) *
            ∑ i : Fin m, ∑ k : Fin K, ‖U s i k ω‖ ^ 2 := by
      intro r
      induction r with
      | zero => simp [zossMiniBatchIterate_zero]
      | succ s ih =>
        rw [zossMiniBatchIterate_succ, zossMiniBatchStep_apply]
        set d_s := zossMiniBatchDir f μ_sm S (coe (J (s + 1) ω)) (fun i k ↦ U (s + 1) i k ω)
          (zossMiniBatchIterate f μ_sm α S w₀ (fun r ↦ coe (J r ω)) (fun r i k ↦ U r i k ω) s)
        have htri : ‖(zossMiniBatchIterate f μ_sm α S w₀
              (fun r ↦ coe (J r ω)) (fun r i k ↦ U r i k ω) s - α (s + 1) • d_s) - w₀‖ ≤
            ‖zossMiniBatchIterate f μ_sm α S w₀
              (fun r ↦ coe (J r ω)) (fun r i k ↦ U r i k ω) s - w₀‖ + ‖α (s + 1) • d_s‖ := by
          have hsub : (zossMiniBatchIterate f μ_sm α S w₀
                (fun r ↦ coe (J r ω)) (fun r i k ↦ U r i k ω) s - α (s + 1) • d_s) - w₀ =
              (zossMiniBatchIterate f μ_sm α S w₀
                (fun r ↦ coe (J r ω)) (fun r i k ↦ U r i k ω) s - w₀) - α (s + 1) • d_s := by
            abel
          rw [hsub]
          exact norm_sub_le _ _
        have hds : ‖d_s‖ ≤ (L / ((m : ℝ) * (K : ℝ))) *
            ∑ i : Fin m, ∑ k : Fin K, ‖U (s + 1) i k ω‖ ^ 2 := by
          dsimp only [d_s]
          rw [zossMiniBatchDir_eq_avg_zossDir, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hs_le := (norm_sum_le Finset.univ _).trans
            (Finset.sum_le_sum fun i _ ↦ zossDir_norm_le_of_lipschitz hL hμ
              (zossMiniBatchIterate f μ_sm α S w₀ (fun r ↦ coe (J r ω)) (fun r a b ↦ U r a b ω) s)
              (S (coe (J (s + 1) ω) i)) (fun k ↦ U (s + 1) i k ω))
          rw [← Finset.mul_sum] at hs_le
          refine (mul_le_mul_of_nonneg_left hs_le (by positivity)).trans_eq ?_
          ring
        have hstep_le : ‖α (s + 1) • d_s‖ ≤
            (|α (s + 1)| * L / ((m : ℝ) * (K : ℝ))) *
              ∑ i : Fin m, ∑ k : Fin K, ‖U (s + 1) i k ω‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs]
          refine (mul_le_mul_of_nonneg_left hds (abs_nonneg _)).trans_eq ?_
          ring
        have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsum_add : ‖zossMiniBatchIterate f μ_sm α S w₀
              (fun r ↦ coe (J r ω)) (fun r i k ↦ U r i k ω) s - α (s + 1) • d_s - w₀‖ ≤
            (|α (s + 1)| * L / ((m : ℝ) * (K : ℝ))) *
                ∑ i : Fin m, ∑ k : Fin K, ‖U (s + 1) i k ω‖ ^ 2 +
              ∑ x ∈ Finset.Icc 1 s, (|α x| * L / ((m : ℝ) * (K : ℝ))) *
                ∑ i : Fin m, ∑ k : Fin K, ‖U x i k ω‖ ^ 2 :=
          htri.trans (by rw [add_comm]; exact add_le_add hstep_le ih)
        rw [hIcc, Finset.sum_insert (by simp)]
        exact hsum_add.trans_eq (by rw [Nat.add_comm s 1])
    exact hprefix T
  have hf_bound : ∀ (w : EuclideanSpace ℝ (Fin d)) (z : Z),
      |f w z| ≤ |f w₀ z| + L * ‖w - w₀‖ := fun w z ↦ by
    have htri : |f w z| ≤ |f w z - f w₀ z| + |f w₀ z| := by
      simpa only [sub_zero] using abs_sub_le (f w z) (f w₀ z) 0
    linarith [hL z w w₀]
  have h_int : Integrable (fun p : ((Fin n → Z) × Ω) × Z ↦ f (Alg p.1.1 p.1.2) p.2) μ := by
    have haesm : AEStronglyMeasurable
        (fun p : ((Fin n → Z) × Ω) × Z ↦ f (Alg p.1.1 p.1.2) p.2) μ :=
      (hf_meas.comp ((hAlg_meas.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    have hdom : Integrable
        (fun p : ((Fin n → Z) × Ω) × Z ↦ |f w₀ p.2| + L * env p.1.2) μ :=
      (hf₀_int.abs.comp_snd (μ := M.prod P)).add (hEnv_μ.const_mul L)
    refine hdom.mono' haesm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := hf_bound (Alg p.1.1 p.1.2) p.2
    have h2 : L * ‖Alg p.1.1 p.1.2 - w₀‖ ≤ L * env p.1.2 :=
      mul_le_mul_of_nonneg_left (hAlg_bound p.1.1 p.1.2) hL_nn
    linarith
  have h_emp_int : ∀ i : Fin n,
      Integrable (fun p : ((Fin n → Z) × Ω) × Z ↦ f (Alg p.1.1 p.1.2) (p.1.1 i)) μ := by
    intro i
    have hpi : Measurable (fun p : ((Fin n → Z) × Ω) × Z ↦ p.1.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have haesm : AEStronglyMeasurable
        (fun p : ((Fin n → Z) × Ω) × Z ↦ f (Alg p.1.1 p.1.2) (p.1.1 i)) μ :=
      (hf_meas.comp ((hAlg_meas.comp measurable_fst).prodMk hpi)).aestronglyMeasurable
    have hf₀_M : Integrable (fun S : Fin n → Z ↦ |f w₀ (S i)|) M :=
      (measurePreserving_eval (fun _ : Fin n ↦ D) i).integrable_comp_of_integrable hf₀_int.abs
    have hdom : Integrable
        (fun p : ((Fin n → Z) × Ω) × Z ↦ |f w₀ (p.1.1 i)| + L * env p.1.2) μ :=
      ((hf₀_M.comp_fst (ν := P)).comp_fst (ν := D)).add (hEnv_μ.const_mul L)
    refine hdom.mono' haesm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := hf_bound (Alg p.1.1 p.1.2) (p.1.1 i)
    have h2 : L * ‖Alg p.1.1 p.1.2 - w₀‖ ≤ L * env p.1.2 :=
      mul_le_mul_of_nonneg_left (hAlg_bound p.1.1 p.1.2) hL_nn
    linarith
  have h_norm_int : ∀ i : Fin n, Integrable (fun p : ((Fin n → Z) × Ω) × Z ↦
      ‖Alg p.1.1 p.1.2 - Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2‖) μ := by
    intro i
    have haesm : AEStronglyMeasurable (fun p : ((Fin n → Z) × Ω) × Z ↦
        ‖Alg p.1.1 p.1.2 - Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2‖) μ :=
      ((hAlg_meas.comp measurable_fst).sub
        (hAlg_meas.comp (measurable_replaceCoord_prod_mb i))).norm.aestronglyMeasurable
    refine (hEnv_μ.const_mul 2).mono' haesm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have htri : ‖Alg p.1.1 p.1.2 - Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2‖ ≤
        ‖Alg p.1.1 p.1.2 - w₀‖ + ‖Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2 - w₀‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le (Alg p.1.1 p.1.2 - w₀) (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2 - w₀)
    linarith [hAlg_bound p.1.1 p.1.2, hAlg_bound (Optimization.replaceCoord p.1.1 i p.2) p.1.2]
  have h_pair_int : ∀ i : Fin n, ∀ S : Fin n → Z, Integrable (fun q : Ω × Z ↦
      ‖Alg S q.1 - Alg (Optimization.replaceCoord S i q.2) q.1‖) (P.prod D) := by
    intro i S
    have hrep_S : Measurable (fun q : Ω × Z ↦ (Optimization.replaceCoord S i q.2, q.1)) := by
      have hcoord : Measurable (fun q : Ω × Z ↦ Optimization.replaceCoord S i q.2) :=
        measurable_pi_iff.2 fun j ↦ by
          by_cases hj : j = i
          · subst hj
            have heq : (fun q : Ω × Z ↦ Optimization.replaceCoord S j q.2 j) = Prod.snd := by
              ext q; simp [Optimization.replaceCoord_apply]
            rw [heq]; exact measurable_snd
          · have heq : (fun q : Ω × Z ↦ Optimization.replaceCoord S i q.2 j) =
                fun _ ↦ S j := by
              ext q; simp [Optimization.replaceCoord_apply, Function.update_of_ne hj]
            rw [heq]; exact measurable_const
      exact hcoord.prodMk measurable_fst
    have hAlg_S : Measurable (fun q : Ω × Z ↦ Alg S q.1) :=
      hAlg_meas.comp (measurable_const.prodMk measurable_fst)
    have haesm : AEStronglyMeasurable (fun q : Ω × Z ↦
        ‖Alg S q.1 - Alg (Optimization.replaceCoord S i q.2) q.1‖) (P.prod D) :=
      (hAlg_S.sub (hAlg_meas.comp hrep_S)).norm.aestronglyMeasurable
    refine ((hEnv_P.comp_fst (ν := D)).const_mul 2).mono' haesm (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have htri : ‖Alg S q.1 - Alg (Optimization.replaceCoord S i q.2) q.1‖ ≤
        ‖Alg S q.1 - w₀‖ + ‖Alg (Optimization.replaceCoord S i q.2) q.1 - w₀‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le (Alg S q.1 - w₀) (Alg (Optimization.replaceCoord S i q.2) q.1 - w₀)
    linarith [hAlg_bound S q.1, hAlg_bound (Optimization.replaceCoord S i q.2) q.1]
  have h_loss_meas : Measurable
      (fun p : ((Fin n → Z) × Ω) × Z ↦ f (Alg p.1.1 p.1.2) p.2) :=
    hf_meas.comp ((hAlg_meas.comp measurable_fst).prodMk measurable_snd)
  have hunif := Optimization.abs_expected_generalizationError_le_of_uniformStability_pi
    (loss := fun z w ↦ f w z) (Alg := Alg) hn h_loss_meas h_int h_emp_int
  have hcoord : ∀ i : Fin n,
      ∫ p : ((Fin n → Z) × Ω) × Z,
          |f (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2) (p.1.1 i) -
            f (Alg p.1.1 p.1.2) (p.1.1 i)| ∂μ ≤
        L * B_stab := by
    intro i
    have hpi : Measurable (fun p : ((Fin n → Z) × Ω) × Z ↦ p.1.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have hΔ_int : Integrable (fun p : ((Fin n → Z) × Ω) × Z ↦
        |f (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2) (p.1.1 i) -
          f (Alg p.1.1 p.1.2) (p.1.1 i)|) μ := by
      have haesm : AEStronglyMeasurable (fun p : ((Fin n → Z) × Ω) × Z ↦
          |f (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2) (p.1.1 i) -
            f (Alg p.1.1 p.1.2) (p.1.1 i)|) μ :=
        (continuous_abs.measurable.comp
          ((hf_meas.comp ((hAlg_meas.comp (measurable_replaceCoord_prod_mb i)).prodMk hpi)).sub
            (hf_meas.comp ((hAlg_meas.comp measurable_fst).prodMk hpi)))).aestronglyMeasurable
      refine ((h_norm_int i).const_mul L).mono' haesm (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact (hL (p.1.1 i) _ _).trans_eq (by rw [norm_sub_rev])
    have hmono :
        ∫ p : ((Fin n → Z) × Ω) × Z,
            |f (Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2) (p.1.1 i) -
              f (Alg p.1.1 p.1.2) (p.1.1 i)| ∂μ ≤
          L * ∫ p : ((Fin n → Z) × Ω) × Z,
            ‖Alg p.1.1 p.1.2 - Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2‖ ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono hΔ_int ((h_norm_int i).const_mul L) fun p ↦
        (hL (p.1.1 i) _ _).trans_eq (by rw [norm_sub_rev])
    have hinner :
        ∫ p : ((Fin n → Z) × Ω) × Z,
            ‖Alg p.1.1 p.1.2 - Alg (Optimization.replaceCoord p.1.1 i p.2) p.1.2‖ ∂μ ≤
          B_stab := by
      rw [integral_prod _ (h_norm_int i), integral_prod _ (h_norm_int i).integral_prod_left]
      have hS : ∀ S : Fin n → Z,
          ∫ ω, ∫ z', ‖Alg S ω - Alg (Optimization.replaceCoord S i z') ω‖ ∂D ∂P ≤ B_stab := by
        intro S
        have hswap : ∫ ω, ∫ z', ‖Alg S ω - Alg (Optimization.replaceCoord S i z') ω‖ ∂D ∂P =
            ∫ z', ∫ ω, ‖Alg S ω - Alg (Optimization.replaceCoord S i z') ω‖ ∂P ∂D :=
          (integral_prod
            (fun q : Ω × Z ↦ ‖Alg S q.1 - Alg (Optimization.replaceCoord S i q.2) q.1‖)
            (h_pair_int i S)).symm.trans
          (integral_prod_symm
            (fun q : Ω × Z ↦ ‖Alg S q.1 - Alg (Optimization.replaceCoord S i q.2) q.1‖)
            (h_pair_int i S))
        rw [hswap]
        have hz' : ∀ z' : Z,
            ∫ ω, ‖Alg S ω - Alg (Optimization.replaceCoord S i z') ω‖ ∂P ≤ B_stab := fun z' ↦
          h_stab S (Optimization.replaceCoord S i z') i (differInOneEntry_replaceCoord S i z')
        refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
          norm_nonneg _) (integrable_const B_stab) (Eventually.of_forall hz')).trans_eq ?_
        rw [integral_const, probReal_univ, one_smul]
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
        integral_nonneg fun _ ↦ norm_nonneg _) (integrable_const B_stab)
        (Eventually.of_forall hS)).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    exact hmono.trans (mul_le_mul_of_nonneg_left hinner hL_nn)
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hcoord i)
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  refine hunif.trans (hsum.trans_eq ?_)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

end MiniBatchGeneralizationBridge

/-! ### Section 2: Mini-Batch ZoSS Unbounded Loss Generalization Theorems (Theorem 4) -/

section MiniBatchGeneralizationTheorems

private lemma one_add_zoss_factor_nonneg_mb {d K n : ℕ} (hn : 1 ≤ n)
    {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) :
    0 ≤ 1 + β * α * gammaKd d K * (1 - 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h1n : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.2 (div_le_one_of_le₀ (Nat.one_le_cast.2 hn) hn_pos.le)
  have hγ : 0 ≤ gammaKd d K := zero_le_one.trans (one_le_gammaKd d K)
  positivity

private lemma sum_Icc_const_thr_le_mb {d K T n : ℕ} {α : ℕ → ℝ} {β α_eff : ℝ}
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
      (fun j hj ↦ one_add_zoss_factor_nonneg_mb hn hβ.le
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
    (Finset.prod_nonneg fun j hj ↦ one_add_zoss_factor_nonneg_mb hn hβ.le
      (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj)))
    hα_eff_nn
  exact hmul.trans_eq' (by ring)

private lemma sum_Icc_decreasing_le_mb {d K T n : ℕ} {α : ℕ → ℝ} {β C : ℝ}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hβ : 0 < β) (hC : 0 < C)
    (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / ((t : ℝ) * gammaKd d K)) :
    gammaKd d K * ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
      (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) ≤
      (Real.exp 1 * (T : ℝ)) ^ (C * β) * min (C + β⁻¹) (C * Real.log (Real.exp 1 * (T : ℝ))) := by
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one (one_le_gammaKd d K)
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
      (fun j hj ↦ one_add_zoss_factor_nonneg_mb hn hβ.le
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
    (Finset.prod_nonneg fun j hj ↦ one_add_zoss_factor_nonneg_mb hn hβ.le
      (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj)))
    (by positivity)
  exact hmul.trans_eq' (by ring)

private lemma zossMiniBatch_uncond_sum_generalization_le {Ω Batch Z : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z}
    [IsProbabilityMeasure P] [IsProbabilityMeasure D] [Fintype Batch] [Nonempty Batch]
    [MeasurableSpace Batch] [DiscreteMeasurableSpace Batch]
    {d m n K T : ℕ} (coe : Batch → Fin m → Fin n)
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n) (hK : 1 ≤ K)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm c : ℝ}
    (hβ : 0 < β) (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm)
    (hμ_ub : μ_sm ≤ c * L * gammaKd d K /
      ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    (hc : 0 ≤ c) {α : ℕ → ℝ} (hα : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {J : ℕ → Ω → Batch} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (h_mean_hit : ∀ iStar : Fin n, (1 / ((Fintype.card Batch : ℕ) : ℝ)) *
      ∑ σ : Batch, (Optimization.batchHitCount (coe σ) iStar : ℝ) = (m : ℝ) / (n : ℝ))
    (hJ_meas : ∀ t : ℕ, Measurable (fun ω ↦ coe (J t ω)))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (coe (J t ω), fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc 1 T,
      IndepFun (fun ω ↦ coe (J t ω)) (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (fun ω ↦ coe (J t ω))
        ((Measure.uniformOfFinset (Finset.univ : Finset Batch)).map coe) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {B_sum : ℝ}
    (hsum_le : gammaKd d K * ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
      (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) ≤ B_sum) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossMiniBatchIterate f μ_sm α p.1.1 w₀
          (fun t ↦ coe (J t p.1.2)) (fun t i k ↦ U t i k p.1.2) T)| ≤
      (((2 + c) * L ^ 2) / (n : ℝ)) * B_sum := by
  let B_stab : ℝ := (((2 + c) * L * gammaKd d K) / (n : ℝ)) *
    ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
      (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ)))
  have hgen := minibatch_expected_lipschitz_generalization_le T coe hn hf_meas hL_nn hL hμ
    α w₀ hJ_meas hU_meas hU_law hf₀_int B_stab
    (fun S S' iStar hdiff ↦ theorem5_minibatch_uncond_stability coe hd hm hn hK hβ hsmooth hL_nn
      hL hμ hμ_ub hα hdiff (h_mean_hit iStar) w₀ hJ_meas hU_meas hstep_indep hJU_indep
      hUi_indep hJ_law hU_law)
  have hpre : L * B_stab = (((2 + c) * L ^ 2) / (n : ℝ)) *
      (gammaKd d K * ∑ t ∈ Finset.Icc 1 T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
        (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ)))) := by
    dsimp only [B_stab]
    ring
  rw [hpre] at hgen
  exact hgen.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))

private lemma zossMiniBatch_uncond_convex_const_log_le {Ω Batch Z : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z}
    [IsProbabilityMeasure P] [IsProbabilityMeasure D] [Fintype Batch] [Nonempty Batch]
    [MeasurableSpace Batch] [DiscreteMeasurableSpace Batch]
    {d m n K T : ℕ} (coe : Batch → Fin m → Fin n)
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun w ↦ f w z))
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm c C : ℝ}
    (hβ : 0 < β) (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm)
    (hμ_ub : μ_sm ≤ c * L * gammaKd d K /
      ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    (hc : 0 ≤ c) (hC : 0 < C) {α : ℕ → ℝ}
    (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_ub : ∀ t ∈ Finset.Icc 1 T, α t ≤
      min (Real.log (1 + C * β * (1 - 1 / gammaKd d K)) / ((T : ℝ) * β * (gammaKd d K - 1)))
        (2 / β))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {J : ℕ → Ω → Batch} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (h_mean_hit : ∀ iStar : Fin n, (1 / ((Fintype.card Batch : ℕ) : ℝ)) *
      ∑ σ : Batch, (Optimization.batchHitCount (coe σ) iStar : ℝ) = (m : ℝ) / (n : ℝ))
    (hJ_meas : ∀ t : ℕ, Measurable (fun ω ↦ coe (J t ω)))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (coe (J t ω), fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc 1 T,
      IndepFun (fun ω ↦ coe (J t ω)) (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (fun ω ↦ coe (J t ω))
        ((Measure.uniformOfFinset (Finset.univ : Finset Batch)).map coe) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossMiniBatchIterate f μ_sm α p.1.1 w₀
          (fun t ↦ coe (J t p.1.2)) (fun t i k ↦ U t i k p.1.2) T)| ≤
      (2 + c) * C * L ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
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
    exact (le_div_iff₀ hβ).1 ((hα_ub t ht1).trans (min_le_right _ _))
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
      ∫ ω, ‖zossMiniBatchIterate f μ_sm α S w₀ (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T -
          zossMiniBatchIterate f μ_sm α S' w₀ (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T‖
          ∂P ≤ B_stab := by
    intro S S' iStar hdiff
    have hcond := theorem5_minibatch_convex_zoss_stability coe hd hm hn hK (Nat.zero_le T)
      hconv hsmooth hL_nn hL hμ (fun t ht ↦ hα_nn t (by simpa using ht)) hαβ hdiff
      (h_mean_hit iStar) w₀ hJ_meas hU_meas hstep_indep
      (fun t ht ↦ hJU_indep t (by simpa using ht))
      (fun t ht ↦ hUi_indep t (by simpa using ht))
      (fun t ht ↦ hJ_law t (by simpa using ht)) hU_law
    rw [cond_eventDeltaZeroMiniBatch_zero] at hcond
    have hden_pos : 0 < (n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by positivity
    have hμ_mul : μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) ≤
        c * L * gammaKd d K / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have h1 := (mul_le_mul_of_nonneg_right hμ_ub hden_pos.le).trans_eq
        (div_mul_cancel₀ _ hden_pos.ne')
      linarith [show μ_sm * (n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) =
        μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) * (n : ℝ) by ring]
    have hC₀_le : (2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) ≤
        (2 + c) * L * gammaKd d K / (n : ℝ) := by
      have h2 : (2 * L / (n : ℝ)) * gammaKd d K + c * L * gammaKd d K / (n : ℝ) =
          (2 + c) * L * gammaKd d K / (n : ℝ) := by ring
      linarith
    have hB_nn : 0 ≤ (2 + c) * L / (n : ℝ) := by positivity
    have hterm_le : ∀ t ∈ Finset.Icc 1 T,
        gammaKd d K * (α t * ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)))) ≤
        α_eff * ∏ _j ∈ Finset.Icc (t + 1) T, (1 + α_eff * r_eff) := by
      intro t ht
      have hα_thr : α t * gammaKd d K ≤ α_eff := by
        dsimp only [α_eff]
        exact mul_le_mul_of_nonneg_right ((hα_ub t ht).trans (min_le_left _ _)) hγ_pos.le
      have hprod_le :
          ∏ j ∈ Finset.Icc (t + 1) T,
            (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) ≤
          ∏ _j ∈ Finset.Icc (t + 1) T, (1 + α_eff * r_eff) := by
        refine prod_Icc_le_prod_Icc
          (fun j hj ↦ add_nonneg zero_le_one (mul_nonneg (mul_nonneg hβ.le
            (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj))) (Real.sqrt_nonneg _)))
          fun j hj ↦ ?_
        have hj1 : j ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) hj
        have hαj_thr : α j * gammaKd d K ≤ α_eff :=
          mul_le_mul_of_nonneg_right ((hα_ub j hj1).trans (min_le_left _ _)) hγ_pos.le
        have hmul_eq : β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) =
            (α j * gammaKd d K) * r_eff := by
          change β * α j * q_sq = (α j * gammaKd d K) * r_eff
          dsimp only [r_eff]
          rw [hq_eq_mul]
          ring
        have hmul_le : (α j * gammaKd d K) * r_eff ≤ α_eff * r_eff :=
          mul_le_mul_of_nonneg_right hαj_thr hr_eff_pos.le
        linarith
      have hmul := mul_le_mul hα_thr hprod_le
        (Finset.prod_nonneg fun j hj ↦ add_nonneg zero_le_one (mul_nonneg (mul_nonneg hβ.le
          (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj))) (Real.sqrt_nonneg _)))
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
      exact (mul_le_mul_of_nonneg_left h1 hB_nn).trans_eq' (by ring)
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
          add_nonneg zero_le_one (mul_nonneg (mul_nonneg hβ.le
            (hα_nn j (Finset.Icc_subset_Icc_left (by omega) hj))) (Real.sqrt_nonneg _))))
    exact (hcond.trans (h0.trans (hsum_le.trans hlog))).trans_eq (by dsimp only [B_stab]; ring)
  have hgen := minibatch_expected_lipschitz_generalization_le T coe hn hf_meas hL_nn hL hμ
    α w₀ hJ_meas hU_meas hU_law hf₀_int B_stab h_stab
  exact hgen.trans_eq (by dsimp only [B_stab]; ring)

private lemma embedding_mean_hitCount {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (iStar : Fin n) :
    (1 / ((Fintype.card (Fin m ↪ Fin n) : ℕ) : ℝ)) *
      ∑ σ : Fin m ↪ Fin n, (Optimization.batchHitCount (σ : Fin m → Fin n) iStar : ℝ) =
      (m : ℝ) / (n : ℝ) := by
  have : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb hmn⟩
  let F : Finset (Fin m ↪ Fin n) := Finset.univ.filter fun σ : Fin m ↪ Fin n ↦ ∃ k, σ k = iStar
  have hhit_ind : ∀ σ : Fin m ↪ Fin n,
      Optimization.batchHitCount (σ : Fin m → Fin n) iStar = if σ ∈ F then 1 else 0 := by
    intro σ
    split_ifs with hσ
    · obtain ⟨k₀, _, huniq⟩ := Optimization.unique_pos_of_mem_range_embedding σ
        (by simpa [F] using hσ)
      rw [Optimization.batchHitCount_apply]
      have hsing : Finset.univ.filter (fun k : Fin m ↦ σ k = iStar) = {k₀} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ huniq k h, fun h ↦ h ▸ by
          obtain ⟨k₁, hk₁⟩ := (by simpa [F] using hσ : ∃ k, σ k = iStar)
          have := huniq k₁ hk₁
          exact this ▸ hk₁⟩
      rw [hsing, Finset.card_singleton]
    · rw [Optimization.batchHitCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hk
      exact hσ (Finset.mem_filter.2 ⟨Finset.mem_univ σ, k, hk⟩)
  have hsum : ∑ σ : Fin m ↪ Fin n, Optimization.batchHitCount (σ : Fin m → Fin n) iStar =
      F.card := by
    simp_rw [hhit_ind, ← Finset.card_filter]
    congr 1
    ext σ
    simp
  have hcard_eq : F.card * n = m * Fintype.card (Fin m ↪ Fin n) :=
    Optimization.card_filter_mem_range_embedding m n iStar
  have hcard_pos : 0 < Fintype.card (Fin m ↪ Fin n) := Fintype.card_pos
  rw [← Nat.cast_sum, hsum]
  have hcast : (F.card : ℝ) * (n : ℝ) = (m : ℝ) * (Fintype.card (Fin m ↪ Fin n) : ℝ) := by
    exact_mod_cast hcard_eq
  field_simp [Nat.cast_ne_zero.2 hcard_pos.ne', Nat.cast_ne_zero.2 (by omega : n ≠ 0)]
  linarith [hcast]

private lemma finFun_mean_hitCount (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (iStar : Fin n) :
    (1 / ((Fintype.card (Fin m → Fin n) : ℕ) : ℝ)) *
      ∑ σ : Fin m → Fin n, (Optimization.batchHitCount σ iStar : ℝ) =
      (m : ℝ) / (n : ℝ) := by
  have : Nonempty (Fin m → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have hsum : ∑ σ : Fin m → Fin n, Optimization.batchHitCount σ iStar = m * n ^ (m - 1) :=
    Optimization.sum_batchHitCount_finFun m n iStar
  have hcard : Fintype.card (Fin m → Fin n) = n * n ^ (m - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
  rw [← Nat.cast_sum, hsum, hcard, Nat.cast_mul, Nat.cast_mul]
  have hpow_ne : ((n ^ (m - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (by omega))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- **Theorem 4 — Without-Replacement Mini-Batch ZoSS Unbounded Loss Generalization
(Constant Stepsize, Logarithmic Regime):**
for without-replacement uniform mini-batch ZoSS (`1 ≤ m ≤ n`) with `L`-Lipschitz, `β`-smooth
losses, `μ_sm ≤ c L Γ_K^d / (n β (3 + d)^{3/2})`, and constant stepsize
`0 ≤ α_t ≤ log(1 + C β) / (T β Γ_K^d)` (`C > 0`), `|ε_gen| ≤ (2 + c) C L^2 / n`, independent of
mini-batch size `m`. -/
theorem theorem4_minibatch_withoutReplacement_constant_log {Ω Z : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d m n K T : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hmn : m ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm c C : ℝ}
    (hβ : 0 < β) (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm)
    (hμ_ub : μ_sm ≤ c * L * gammaKd d K /
      ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    (hc : 0 ≤ c) (hC : 0 < C) {α : ℕ → ℝ}
    (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_ub : ∀ t ∈ Finset.Icc 1 T,
      α t ≤ Real.log (1 + C * β) / ((T : ℝ) * β * gammaKd d K))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {J : ℕ → Ω → (Fin m ↪ Fin n)} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (fun ω ↦ (J t ω : Fin m → Fin n)))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun
      (fun t : ℕ ↦ fun ω ↦ ((J t ω : Fin m → Fin n), fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc 1 T,
      IndepFun (fun ω ↦ (J t ω : Fin m → Fin n))
        (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (fun ω ↦ (J t ω : Fin m → Fin n))
        (@Measure.map _ _ ⊤ _ DFunLike.coe
          (@Measure.uniformOfFinset _ ⊤ (Finset.univ : Finset (Fin m ↪ Fin n)))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossMiniBatchIterate f μ_sm α p.1.1 w₀
          (fun t ↦ (J t p.1.2 : Fin m → Fin n)) (fun t i k ↦ U t i k p.1.2) T)| ≤
      (2 + c) * C * L ^ 2 / (n : ℝ) := by
  let _ : MeasurableSpace (Fin m ↪ Fin n) := ⊤
  have _ : DiscreteMeasurableSpace (Fin m ↪ Fin n) := ⟨fun _ ↦ trivial⟩
  have : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb hmn⟩
  have hn : 1 ≤ n := le_trans hm hmn
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one (one_le_gammaKd d K)
  let α_eff : ℝ := Real.log (1 + C * β) / ((T : ℝ) * β)
  have hα_eff_nn : 0 ≤ α_eff :=
    div_nonneg (Real.log_nonneg (by linarith [mul_pos hC hβ])) (by positivity)
  have hα_eff_le : ∀ t ∈ Finset.Icc 1 T, α t * gammaKd d K ≤ α_eff := fun t ht ↦
    (mul_le_mul_of_nonneg_right (hα_ub t ht) hγ_pos.le).trans_eq (by dsimp only [α_eff]; field_simp)
  have hlog : ∑ _t ∈ Finset.Icc 1 T, α_eff * ∏ _j ∈ Finset.Icc (_t + 1) T, (1 + α_eff * β) ≤ C := by
    simpa only [one_mul] using
      Optimization.sum_const_prod_one_add_le_log_of_pos (B := 1) hT zero_le_one hβ hC
        hα_eff_nn le_rfl
  have hsum_le := (sum_Icc_const_thr_le_mb hn hβ hα_eff_nn hα_nn hα_eff_le).trans hlog
  exact (zossMiniBatch_uncond_sum_generalization_le DFunLike.coe hd hm hn hK hf_meas hβ
    hsmooth hL_nn hL hμ hμ_ub hc hα_nn w₀ hf₀_int (embedding_mean_hitCount hm hmn)
    hJ_meas hU_meas hstep_indep hJU_indep hUi_indep hJ_law hU_law hsum_le).trans_eq (by ring)

/-- **Theorem 4 — Without-Replacement Mini-Batch ZoSS Unbounded Loss Generalization
(Convex Constant Stepsize, Logarithmic Regime):**
for convex `L`-Lipschitz, `β`-smooth losses under without-replacement uniform mini-batch ZoSS
(`1 ≤ m ≤ n`) with `0 ≤ α_t ≤ min (log(1 + C β (1 - 1 / Γ_K^d)) / (T β (Γ_K^d - 1))) (2 / β)`,
`|ε_gen| ≤ (2 + c) C L^2 / n`, independent of mini-batch size `m`. -/
theorem theorem4_minibatch_withoutReplacement_convex_constant_log {Ω Z : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z}
    [IsProbabilityMeasure P] [IsProbabilityMeasure D] {d m n K T : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hmn : m ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun w ↦ f w z))
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm c C : ℝ}
    (hβ : 0 < β) (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm)
    (hμ_ub : μ_sm ≤ c * L * gammaKd d K /
      ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    (hc : 0 ≤ c) (hC : 0 < C) {α : ℕ → ℝ}
    (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_ub : ∀ t ∈ Finset.Icc 1 T, α t ≤
      min (Real.log (1 + C * β * (1 - 1 / gammaKd d K)) / ((T : ℝ) * β * (gammaKd d K - 1)))
        (2 / β))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {J : ℕ → Ω → (Fin m ↪ Fin n)} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (fun ω ↦ (J t ω : Fin m → Fin n)))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun
      (fun t : ℕ ↦ fun ω ↦ ((J t ω : Fin m → Fin n), fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc 1 T,
      IndepFun (fun ω ↦ (J t ω : Fin m → Fin n))
        (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (fun ω ↦ (J t ω : Fin m → Fin n))
        (@Measure.map _ _ ⊤ _ DFunLike.coe
          (@Measure.uniformOfFinset _ ⊤ (Finset.univ : Finset (Fin m ↪ Fin n)))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossMiniBatchIterate f μ_sm α p.1.1 w₀
          (fun t ↦ (J t p.1.2 : Fin m → Fin n)) (fun t i k ↦ U t i k p.1.2) T)| ≤
      (2 + c) * C * L ^ 2 / (n : ℝ) := by
  let _ : MeasurableSpace (Fin m ↪ Fin n) := ⊤
  have _ : DiscreteMeasurableSpace (Fin m ↪ Fin n) := ⟨fun _ ↦ trivial⟩
  have : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb hmn⟩
  exact zossMiniBatch_uncond_convex_const_log_le DFunLike.coe hd hm (le_trans hm hmn) hK hT
    hf_meas hconv hβ hsmooth hL_nn hL hμ hμ_ub hc hC hα_nn hα_ub w₀ hf₀_int
    (embedding_mean_hitCount hm hmn) hJ_meas hU_meas hstep_indep hJU_indep hUi_indep hJ_law hU_law

/-- **Theorem 4 — Without-Replacement Mini-Batch ZoSS Unbounded Loss Generalization
(Constant Stepsize, Exponential Regime):**
for without-replacement uniform mini-batch ZoSS (`1 ≤ m ≤ n`) with `0 ≤ α_t ≤ C / (T Γ_K^d)`,
`|ε_gen| ≤ L^2 (2 + c) (exp(C β) - 1) / (n β)`, independent of mini-batch size `m`. -/
theorem theorem4_minibatch_withoutReplacement_constant_exp {Ω Z : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d m n K T : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hmn : m ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm c C : ℝ}
    (hβ : 0 < β) (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm)
    (hμ_ub : μ_sm ≤ c * L * gammaKd d K /
      ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    (hc : 0 ≤ c) (hC : 0 < C) {α : ℕ → ℝ}
    (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_ub : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / ((T : ℝ) * gammaKd d K))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {J : ℕ → Ω → (Fin m ↪ Fin n)} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (fun ω ↦ (J t ω : Fin m → Fin n)))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun
      (fun t : ℕ ↦ fun ω ↦ ((J t ω : Fin m → Fin n), fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc 1 T,
      IndepFun (fun ω ↦ (J t ω : Fin m → Fin n))
        (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (fun ω ↦ (J t ω : Fin m → Fin n))
        (@Measure.map _ _ ⊤ _ DFunLike.coe
          (@Measure.uniformOfFinset _ ⊤ (Finset.univ : Finset (Fin m ↪ Fin n)))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossMiniBatchIterate f μ_sm α p.1.1 w₀
          (fun t ↦ (J t p.1.2 : Fin m → Fin n)) (fun t i k ↦ U t i k p.1.2) T)| ≤
      L ^ 2 * (2 + c) * (Real.exp (C * β) - 1) / ((n : ℝ) * β) := by
  let _ : MeasurableSpace (Fin m ↪ Fin n) := ⊤
  have _ : DiscreteMeasurableSpace (Fin m ↪ Fin n) := ⟨fun _ ↦ trivial⟩
  have : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb hmn⟩
  have hn : 1 ≤ n := le_trans hm hmn
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one (one_le_gammaKd d K)
  let α_eff : ℝ := C / (T : ℝ)
  have hα_eff_nn : 0 ≤ α_eff := by positivity
  have hα_eff_le : ∀ t ∈ Finset.Icc 1 T, α t * gammaKd d K ≤ α_eff := fun t ht ↦
    (mul_le_mul_of_nonneg_right (hα_ub t ht) hγ_pos.le).trans_eq (by dsimp only [α_eff]; field_simp)
  have hsum_le := (sum_Icc_const_thr_le_mb hn hβ hα_eff_nn hα_nn hα_eff_le).trans
    (Optimization.sum_const_prod_one_add_le_exp_sub_one hT hβ hα_eff_nn le_rfl)
  exact (zossMiniBatch_uncond_sum_generalization_le DFunLike.coe hd hm hn hK hf_meas hβ
    hsmooth hL_nn hL hμ hμ_ub hc hα_nn w₀ hf₀_int (embedding_mean_hitCount hm hmn)
    hJ_meas hU_meas hstep_indep hJU_indep hUi_indep hJ_law hU_law hsum_le).trans_eq
    (by field_simp)

/-- **Theorem 4 — Without-Replacement Mini-Batch ZoSS Unbounded Loss Generalization
(Decreasing Stepsize Regime):**
for without-replacement uniform mini-batch ZoSS (`1 ≤ m ≤ n`) with `0 ≤ α_t ≤ C / (t Γ_K^d)`,
`|ε_gen| ≤ ((2 + c) L^2 (e T)^{C β} / n) min(C + β⁻¹, C log(e T))`, independent of mini-batch
size `m`. -/
theorem theorem4_minibatch_withoutReplacement_decreasing {Ω Z : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d m n K T : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hmn : m ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm c C : ℝ}
    (hβ : 0 < β) (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm)
    (hμ_ub : μ_sm ≤ c * L * gammaKd d K /
      ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    (hc : 0 ≤ c) (hC : 0 < C) {α : ℕ → ℝ}
    (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_ub : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / ((t : ℝ) * gammaKd d K))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {J : ℕ → Ω → (Fin m ↪ Fin n)} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (fun ω ↦ (J t ω : Fin m → Fin n)))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun
      (fun t : ℕ ↦ fun ω ↦ ((J t ω : Fin m → Fin n), fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc 1 T,
      IndepFun (fun ω ↦ (J t ω : Fin m → Fin n))
        (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (fun ω ↦ (J t ω : Fin m → Fin n))
        (@Measure.map _ _ ⊤ _ DFunLike.coe
          (@Measure.uniformOfFinset _ ⊤ (Finset.univ : Finset (Fin m ↪ Fin n)))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossMiniBatchIterate f μ_sm α p.1.1 w₀
          (fun t ↦ (J t p.1.2 : Fin m → Fin n)) (fun t i k ↦ U t i k p.1.2) T)| ≤
      ((2 + c) * L ^ 2 * (Real.exp 1 * (T : ℝ)) ^ (C * β) / (n : ℝ)) *
        min (C + β⁻¹) (C * Real.log (Real.exp 1 * (T : ℝ))) := by
  let _ : MeasurableSpace (Fin m ↪ Fin n) := ⊤
  have _ : DiscreteMeasurableSpace (Fin m ↪ Fin n) := ⟨fun _ ↦ trivial⟩
  have : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb hmn⟩
  have hn : 1 ≤ n := le_trans hm hmn
  have hsum_le := sum_Icc_decreasing_le_mb hn hT hβ hC hα_nn hα_ub
  exact (zossMiniBatch_uncond_sum_generalization_le DFunLike.coe hd hm hn hK hf_meas hβ
    hsmooth hL_nn hL hμ hμ_ub hc hα_nn w₀ hf₀_int (embedding_mean_hitCount hm hmn)
    hJ_meas hU_meas hstep_indep hJU_indep hUi_indep hJ_law hU_law hsum_le).trans_eq (by ring)

/-- **Theorem 4 — With-Replacement Mini-Batch ZoSS Unbounded Loss Generalization
(Constant Stepsize, Logarithmic Regime):**
for with-replacement uniform mini-batch ZoSS (`1 ≤ m`, `1 ≤ n`) with
`0 ≤ α_t ≤ log(1 + C β) / (T β Γ_K^d)`, `|ε_gen| ≤ (2 + c) C L^2 / n`, independent of
mini-batch size `m`. -/
theorem theorem4_minibatch_withReplacement_constant_log {Ω Z : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d m n K T : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm c C : ℝ}
    (hβ : 0 < β) (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm)
    (hμ_ub : μ_sm ≤ c * L * gammaKd d K /
      ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    (hc : 0 ≤ c) (hC : 0 < C) {α : ℕ → ℝ}
    (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_ub : ∀ t ∈ Finset.Icc 1 T,
      α t ≤ Real.log (1 + C * β) / ((T : ℝ) * β * gammaKd d K))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {J : ℕ → Ω → (Fin m → Fin n)} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (J t))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (J t ω, fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc 1 T,
      IndepFun (J t) (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (J t) ((Measure.uniformOfFinset (Finset.univ : Finset (Fin m → Fin n))).map id) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossMiniBatchIterate f μ_sm α p.1.1 w₀
          (fun t ↦ J t p.1.2) (fun t i k ↦ U t i k p.1.2) T)| ≤
      (2 + c) * C * L ^ 2 / (n : ℝ) := by
  have : Nonempty (Fin m → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one (one_le_gammaKd d K)
  let α_eff : ℝ := Real.log (1 + C * β) / ((T : ℝ) * β)
  have hα_eff_nn : 0 ≤ α_eff :=
    div_nonneg (Real.log_nonneg (by linarith [mul_pos hC hβ])) (by positivity)
  have hα_eff_le : ∀ t ∈ Finset.Icc 1 T, α t * gammaKd d K ≤ α_eff := fun t ht ↦
    (mul_le_mul_of_nonneg_right (hα_ub t ht) hγ_pos.le).trans_eq (by dsimp only [α_eff]; field_simp)
  have hlog : ∑ _t ∈ Finset.Icc 1 T, α_eff * ∏ _j ∈ Finset.Icc (_t + 1) T, (1 + α_eff * β) ≤ C := by
    simpa only [one_mul] using
      Optimization.sum_const_prod_one_add_le_log_of_pos (B := 1) hT zero_le_one hβ hC
        hα_eff_nn le_rfl
  have hsum_le := (sum_Icc_const_thr_le_mb hn hβ hα_eff_nn hα_nn hα_eff_le).trans hlog
  exact (zossMiniBatch_uncond_sum_generalization_le id hd hm hn hK hf_meas hβ
    hsmooth hL_nn hL hμ hμ_ub hc hα_nn w₀ hf₀_int (finFun_mean_hitCount m n hm hn)
    hJ_meas hU_meas hstep_indep hJU_indep hUi_indep hJ_law hU_law hsum_le).trans_eq (by ring)

/-- **Theorem 4 — With-Replacement Mini-Batch ZoSS Unbounded Loss Generalization
(Convex Constant Stepsize, Logarithmic Regime):**
for convex `L`-Lipschitz, `β`-smooth losses under with-replacement uniform mini-batch ZoSS
(`1 ≤ m`, `1 ≤ n`) with
`0 ≤ α_t ≤ min (log(1 + C β (1 - 1 / Γ_K^d)) / (T β (Γ_K^d - 1))) (2 / β)`,
`|ε_gen| ≤ (2 + c) C L^2 / n`, independent of mini-batch size `m`. -/
theorem theorem4_minibatch_withReplacement_convex_constant_log {Ω Z : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z}
    [IsProbabilityMeasure P] [IsProbabilityMeasure D] {d m n K T : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun w ↦ f w z))
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm c C : ℝ}
    (hβ : 0 < β) (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm)
    (hμ_ub : μ_sm ≤ c * L * gammaKd d K /
      ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    (hc : 0 ≤ c) (hC : 0 < C) {α : ℕ → ℝ}
    (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_ub : ∀ t ∈ Finset.Icc 1 T, α t ≤
      min (Real.log (1 + C * β * (1 - 1 / gammaKd d K)) / ((T : ℝ) * β * (gammaKd d K - 1)))
        (2 / β))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {J : ℕ → Ω → (Fin m → Fin n)} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (J t))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (J t ω, fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc 1 T,
      IndepFun (J t) (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (J t) ((Measure.uniformOfFinset (Finset.univ : Finset (Fin m → Fin n))).map id) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossMiniBatchIterate f μ_sm α p.1.1 w₀
          (fun t ↦ J t p.1.2) (fun t i k ↦ U t i k p.1.2) T)| ≤
      (2 + c) * C * L ^ 2 / (n : ℝ) := by
  have : Nonempty (Fin m → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  exact zossMiniBatch_uncond_convex_const_log_le id hd hm hn hK hT
    hf_meas hconv hβ hsmooth hL_nn hL hμ hμ_ub hc hC hα_nn hα_ub w₀ hf₀_int
    (finFun_mean_hitCount m n hm hn) hJ_meas hU_meas hstep_indep hJU_indep hUi_indep hJ_law hU_law

/-- **Theorem 4 — With-Replacement Mini-Batch ZoSS Unbounded Loss Generalization
(Constant Stepsize, Exponential Regime):**
for with-replacement uniform mini-batch ZoSS (`1 ≤ m`, `1 ≤ n`) with `0 ≤ α_t ≤ C / (T Γ_K^d)`,
`|ε_gen| ≤ L^2 (2 + c) (exp(C β) - 1) / (n β)`, independent of mini-batch size `m`. -/
theorem theorem4_minibatch_withReplacement_constant_exp {Ω Z : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d m n K T : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm c C : ℝ}
    (hβ : 0 < β) (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm)
    (hμ_ub : μ_sm ≤ c * L * gammaKd d K /
      ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    (hc : 0 ≤ c) (hC : 0 < C) {α : ℕ → ℝ}
    (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_ub : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / ((T : ℝ) * gammaKd d K))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {J : ℕ → Ω → (Fin m → Fin n)} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (J t))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (J t ω, fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc 1 T,
      IndepFun (J t) (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (J t) ((Measure.uniformOfFinset (Finset.univ : Finset (Fin m → Fin n))).map id) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossMiniBatchIterate f μ_sm α p.1.1 w₀
          (fun t ↦ J t p.1.2) (fun t i k ↦ U t i k p.1.2) T)| ≤
      L ^ 2 * (2 + c) * (Real.exp (C * β) - 1) / ((n : ℝ) * β) := by
  have : Nonempty (Fin m → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have hγ_pos : 0 < gammaKd d K := lt_of_lt_of_le zero_lt_one (one_le_gammaKd d K)
  let α_eff : ℝ := C / (T : ℝ)
  have hα_eff_nn : 0 ≤ α_eff := by positivity
  have hα_eff_le : ∀ t ∈ Finset.Icc 1 T, α t * gammaKd d K ≤ α_eff := fun t ht ↦
    (mul_le_mul_of_nonneg_right (hα_ub t ht) hγ_pos.le).trans_eq (by dsimp only [α_eff]; field_simp)
  have hsum_le := (sum_Icc_const_thr_le_mb hn hβ hα_eff_nn hα_nn hα_eff_le).trans
    (Optimization.sum_const_prod_one_add_le_exp_sub_one hT hβ hα_eff_nn le_rfl)
  exact (zossMiniBatch_uncond_sum_generalization_le id hd hm hn hK hf_meas hβ
    hsmooth hL_nn hL hμ hμ_ub hc hα_nn w₀ hf₀_int (finFun_mean_hitCount m n hm hn)
    hJ_meas hU_meas hstep_indep hJU_indep hUi_indep hJ_law hU_law hsum_le).trans_eq
    (by field_simp)

/-- **Theorem 4 — With-Replacement Mini-Batch ZoSS Unbounded Loss Generalization
(Decreasing Stepsize Regime):**
for with-replacement uniform mini-batch ZoSS (`1 ≤ m`, `1 ≤ n`) with `0 ≤ α_t ≤ C / (t Γ_K^d)`,
`|ε_gen| ≤ ((2 + c) L^2 (e T)^{C β} / n) min(C + β⁻¹, C log(e T))`, independent of mini-batch
size `m`. -/
theorem theorem4_minibatch_withReplacement_decreasing {Ω Z : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Z] {P : Measure Ω} {D : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure D] {d m n K T : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm c C : ℝ}
    (hβ : 0 < β) (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm)
    (hμ_ub : μ_sm ≤ c * L * gammaKd d K /
      ((n : ℝ) * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)))
    (hc : 0 ≤ c) (hC : 0 < C) {α : ℕ → ℝ}
    (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_ub : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / ((t : ℝ) * gammaKd d K))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {J : ℕ → Ω → (Fin m → Fin n)} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (J t))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (J t ω, fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc 1 T,
      IndepFun (J t) (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc 1 T,
      HasLaw (J t) ((Measure.uniformOfFinset (Finset.univ : Finset (Fin m → Fin n))).map id) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    |generalizationError
        (((Measure.pi (fun _ : Fin n ↦ D)).prod P).prod D) D f (fun p ↦ p.1.1)
        (fun p ↦ zossMiniBatchIterate f μ_sm α p.1.1 w₀
          (fun t ↦ J t p.1.2) (fun t i k ↦ U t i k p.1.2) T)| ≤
      ((2 + c) * L ^ 2 * (Real.exp 1 * (T : ℝ)) ^ (C * β) / (n : ℝ)) *
        min (C + β⁻¹) (C * Real.log (Real.exp 1 * (T : ℝ))) := by
  have : Nonempty (Fin m → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have hsum_le := sum_Icc_decreasing_le_mb hn hT hβ hC hα_nn hα_ub
  exact (zossMiniBatch_uncond_sum_generalization_le id hd hm hn hK hf_meas hβ
    hsmooth hL_nn hL hμ hμ_ub hc hα_nn w₀ hf₀_int (finFun_mean_hitCount m n hm hn)
    hJ_meas hU_meas hstep_indep hJU_indep hUi_indep hJ_law hU_law hsum_le).trans_eq (by ring)

end MiniBatchGeneralizationTheorems

end Papers.arxiv_2202_06880
