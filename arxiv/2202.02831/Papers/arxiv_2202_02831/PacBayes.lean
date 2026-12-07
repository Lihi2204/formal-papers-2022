module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Hans Kersting, Frank
   Proske, Francis Bach, Aurelien Lucchi, "Anticorrelated Noise Injection for Improved
   Generalization", arXiv:2202.02831 (v3), https://arxiv.org/abs/2202.02831. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PacBayes.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2202_02831.Defs

import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Connection with PAC-Bayes Bounds and Expected Sharpness

This module formalizes Section 2.2 (`sec:conection_pacbayes`) of `arXiv:2202.02831v3`, proving the
fixed-temperature expected-sharpness PAC-Bayes generalization bound (`thm:pac`) and the exact
quadratic expected-sharpness identity relating expected perturbation loss to the Hessian trace
(`eq:trace_hess_pac`). All proofs use standard Lean axioms.

## Main declarations

* `pacBayes_expected_sharpness_bound_Icc`: one-sided fixed-temperature expected-sharpness
  PAC-Bayes bound for any jointly measurable loss with values in `[a, b]`.
* `pacBayes_expected_sharpness_bound`: Theorem `thm:pac` (`paper.tex:312-321`) with the exact
  `lam / (2 * M)` variance term when `b - a ≤ 2` (in particular for `[0, 1]`-bounded losses).
* `expected_sharpness_quadratic_eq`: exact quadratic expected-sharpness identity
  `∫ ω, L (w* + ζ ω) ∂μ - L w* = (s ^ 2 / 2) * Tr(H)` (`eq:trace_hess_pac`, `paper.tex:327`).
* `expected_sharpness_quadratic_bernoulli`: specialization to symmetric centered Bernoulli noise.
* `exists_pacBayes_expected_sharpness_witness`: non-vacuity witness on `Bool` with distinct
  non-uniform `P ≠ Q`, finite positive KL divergence, and non-constant bounded loss.

## Source correspondence

Corresponds to Section 2.2 (`paper.tex:308-331`, `thm:pac` and `eq:trace_hess_pac`).

## Formalization Notes

None (the positivity condition `0 < lam` required by the `1 / lam` factor in `thm:pac` is treated
as a standing assumption).
-/

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2202_02831

public section

/-! ### Private Helpers for Bounded Product Expectations -/

private lemma abs_sub_le_of_mem_Icc {x y a b : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : |x - y| ≤ b - a :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma empiricalExpectation_mem_Icc {α : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → α) {f : α → ℝ} {a b : ℝ} (hf : ∀ z, f z ∈ Set.Icc a b) :
    empiricalExpectation x f ∈ Set.Icc a b := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_inv_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [empiricalExpectation_def, Fintype.card_fin]
  constructor
  · have hsum : (n : ℝ) * a ≤ ∑ i : Fin n, f (x i) := by
      calc (n : ℝ) * a = ∑ _ : Fin n, a := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, f (x i) := Finset.sum_le_sum fun i _ ↦ (hf (x i)).1
    calc a = (n : ℝ)⁻¹ * ((n : ℝ) * a) := (inv_mul_cancel_left₀ hn_ne a).symm
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) := mul_le_mul_of_nonneg_left hsum hn_inv_nn
  · have hsum : ∑ i : Fin n, f (x i) ≤ (n : ℝ) * b := by
      calc ∑ i : Fin n, f (x i) ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ ↦ (hf (x i)).2
        _ = (n : ℝ) * b := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) ≤ (n : ℝ)⁻¹ * ((n : ℝ) * b) :=
          mul_le_mul_of_nonneg_left hsum hn_inv_nn
      _ = b := inv_mul_cancel_left₀ hn_ne b

private lemma integral_kernel_mem_Icc {α : Type*} [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    {f : α → ℝ} (hf_meas : Measurable f) {a b : ℝ} (hf_bdd : ∀ z, f z ∈ Set.Icc a b) :
    ∫ z, f z ∂P_X ∈ Set.Icc a b := by
  have hf_int : Integrable f P_X :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (max |a| |b|)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le_max_abs_abs (hf_bdd z).1 (hf_bdd z).2)
  constructor
  · calc a = ∫ _ : α, a ∂P_X := by simp
      _ ≤ ∫ z, f z ∂P_X := integral_mono (integrable_const a) hf_int fun z ↦ (hf_bdd z).1
  · calc ∫ z, f z ∂P_X ≤ ∫ _ : α, b ∂P_X :=
          integral_mono hf_int (integrable_const b) fun z ↦ (hf_bdd z).2
      _ = b := by simp

private lemma measurable_integral_kernel {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    {P_X : Measure α} [IsProbabilityMeasure P_X]
    {K : ℋ → α → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable (fun h ↦ ∫ z, K h z ∂P_X) :=
  (StronglyMeasurable.integral_prod_right hK.stronglyMeasurable).measurable

private lemma measurable_empiricalExpectation_kernel {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α]
    {n : ℕ} {K : ℋ → α → ℝ} (hK : Measurable (Function.uncurry K)) (x : Fin n → α) :
    Measurable (fun h ↦ empiricalExpectation x (K h)) := by
  simp_rw [empiricalExpectation_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    hK.comp (measurable_id.prodMk measurable_const))

private lemma measurable_uncurry_integral_sub_empirical {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α]
    {P_X : Measure α} [IsProbabilityMeasure P_X] {n : ℕ}
    {K : ℋ → α → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry fun (h : ℋ) (x : Fin n → α) ↦
      (∫ z, K h z ∂P_X) - empiricalExpectation x (K h)) := by
  refine (measurable_integral_kernel hK).comp measurable_fst |>.sub ?_
  simp_rw [empiricalExpectation_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    hK.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

private lemma integral_sub_empirical_eq {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X] {n : ℕ} (hn : 0 < n)
    {K : ℋ → α → ℝ} (hK : Measurable (Function.uncurry K))
    {a b : ℝ} (hK_bdd : ∀ h z, K h z ∈ Set.Icc a b)
    (Q : Measure ℋ) [IsProbabilityMeasure Q] (x : Fin n → α) :
    ∫ h, ((∫ z, K h z ∂P_X) - empiricalExpectation x (K h)) ∂Q =
      (∫ h, (∫ z, K h z ∂P_X) ∂Q) - ∫ h, empiricalExpectation x (K h) ∂Q := by
  have hpop_mem : ∀ h, ∫ z, K h z ∂P_X ∈ Set.Icc a b := fun h ↦
    integral_kernel_mem_Icc P_X (hK.comp (measurable_const.prodMk measurable_id)) (hK_bdd h)
  have hemp_mem : ∀ h, empiricalExpectation x (K h) ∈ Set.Icc a b := fun h ↦
    empiricalExpectation_mem_Icc hn x (hK_bdd h)
  have hpop_int : Integrable (fun h ↦ ∫ z, K h z ∂P_X) Q :=
    Integrable.of_bound (measurable_integral_kernel hK).aestronglyMeasurable (max |a| |b|)
      (ae_of_all _ fun h ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hpop_mem h).1 (hpop_mem h).2)
  have hemp_int : Integrable (fun h ↦ empiricalExpectation x (K h)) Q :=
    Integrable.of_bound (measurable_empiricalExpectation_kernel hK x).aestronglyMeasurable
      (max |a| |b|) (ae_of_all _ fun h ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hemp_mem h).1 (hemp_mem h).2)
  exact integral_sub hpop_int hemp_int

private lemma integral_exp_empiricalExpectation_sub_le {α : Type*} [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X] {n : ℕ} (hn : 0 < n)
    {f : α → ℝ} (hf_meas : Measurable f) {v psi1 : ℝ}
    (h1 : ∫ z, Real.exp ((v / (n : ℝ)) * ((∫ y, f y ∂P_X) - f z)) ∂P_X ≤ Real.exp psi1) :
    ∫ x : Fin n → α,
      Real.exp (v * ((∫ z, f z ∂P_X) - empiricalExpectation x f))
      ∂(Measure.pi fun _ : Fin n ↦ P_X) ≤ Real.exp ((n : ℝ) * psi1) := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P_X
  let m : ℝ := ∫ y, f y ∂P_X
  let Y : Fin n → (Fin n → α) → ℝ := fun i x ↦ m - f (x i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    measurable_const.sub (hf_meas.comp (measurable_pi_apply i))
  have hindep : iIndepFun Y Pn :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ P_X) (fun _ ↦ aemeasurable_id)).comp
      (fun _ z ↦ m - f z) (fun _ ↦ measurable_const.sub hf_meas)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfun_eq : (fun x : Fin n → α ↦ Real.exp (v * (m - empiricalExpectation x f))) =
      fun x ↦ Real.exp ((v / (n : ℝ)) * (∑ i : Fin n, Y i) x) := by
    ext x
    rw [Finset.sum_apply]
    congr 1
    simp only [Y, empiricalExpectation_def, Fintype.card_fin, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  rw [hfun_eq]
  change mgf (∑ i : Fin n, Y i) Pn (v / (n : ℝ)) ≤ Real.exp ((n : ℝ) * psi1)
  rw [iIndepFun.mgf_sum hindep hY_meas Finset.univ]
  have hid : ∀ i : Fin n, IdentDistrib (Y i) (fun z ↦ m - f z) Pn P_X := fun i ↦
    ⟨(hY_meas i).aemeasurable, (measurable_const.sub hf_meas).aemeasurable, by
      refine (Measure.map_map (measurable_const.sub hf_meas) (measurable_pi_apply i)).symm.trans ?_
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P_X) i).map_eq]
      rfl⟩
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      mgf (Y i) Pn (v / (n : ℝ)) ≤ Real.exp psi1 := fun i _ ↦ by
    rw [mgf_congr_of_identDistrib (Y i) (fun z ↦ m - f z) (hid i)]
    exact h1
  calc ∏ i : Fin n, mgf (Y i) Pn (v / (n : ℝ))
      ≤ ∏ _ : Fin n, Real.exp psi1 := by
        gcongr with i hi
        · exact fun _ _ ↦ mgf_nonneg
        · exact hterm i hi
    _ = Real.exp ((n : ℝ) * psi1) := by
        rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]

/-! ### Expected-Sharpness PAC-Bayes Bound -/

/-- **One-sided fixed-temperature expected-sharpness PAC-Bayes bound** for losses with values in
`[a, b]`: for any prior `P`, data distribution `P_X`, sample size `M > 0`, inverse temperature
`lam > 0`, and confidence `δ > 0`, with probability at least `1 - δ` over an i.i.d. sample
`S : Fin M → α`, simultaneously for every posterior `Q` with `klDiv Q P ≠ ∞` and every reference
point `wStar : ℋ`, the expected population loss is bounded by the empirical loss at `wStar`,
the Hoeffding variance term `lam * (b - a) ^ 2 / (8 * M)`, the confidence term
`(1 / lam) * log (1 / δ)`, the expected sharpness
`(∫ w, empiricalExpectation S (ℓ w) ∂Q) - empiricalExpectation S (ℓ wStar)`, and the KL
complexity term `(1 / lam) * (klDiv Q P).toReal`. -/
theorem pacBayes_expected_sharpness_bound_Icc
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {M : ℕ} (hM : 0 < M)
    {ℓ : ℋ → α → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {a b : ℝ} (hℓ_bdd : ∀ h z, ℓ h z ∈ Set.Icc a b)
    {lam : ℝ} (hlam : 0 < lam)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set (Fin M → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin M ↦ P_X).real E ∧
      ∀ S ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ → ∀ wStar : ℋ,
        (∫ w, (∫ z, ℓ w z ∂P_X) ∂Q) ≤
          empiricalExpectation S (ℓ wStar) + lam * (b - a) ^ 2 / (8 * (M : ℝ)) +
            (1 / lam) * Real.log (1 / δ) +
            ((∫ w, empiricalExpectation S (ℓ w) ∂Q) - empiricalExpectation S (ℓ wStar)) +
            (1 / lam) * (klDiv Q P).toReal := by
  let PM : Measure (Fin M → α) := Measure.pi fun _ : Fin M ↦ P_X
  let Δ : ℋ → (Fin M → α) → ℝ := fun h S ↦ (∫ z, ℓ h z ∂P_X) - empiricalExpectation S (ℓ h)
  have hΔ_meas : Measurable (Function.uncurry Δ) :=
    measurable_uncurry_integral_sub_empirical hℓ
  have hℓ_h_meas : ∀ h, Measurable (ℓ h) := fun h ↦
    hℓ.comp (measurable_const.prodMk measurable_id)
  have hΔ_bdd : ∀ h S, |Δ h S| ≤ b - a := fun h S ↦
    abs_sub_le_of_mem_Icc (integral_kernel_mem_Icc P_X (hℓ_h_meas h) (hℓ_bdd h))
      (empiricalExpectation_mem_Icc hM S (hℓ_bdd h))
  let psi : ℝ := lam ^ 2 * (b - a) ^ 2 / (8 * (M : ℝ))
  have hpsi : ∀ h, ∫ S, Real.exp (lam * Δ h S) ∂PM ≤ Real.exp psi := by
    intro h
    have h1 : ∫ z, Real.exp ((lam / (M : ℝ)) * ((∫ y, ℓ h y ∂P_X) - ℓ h z)) ∂P_X ≤
        Real.exp ((lam / (M : ℝ)) ^ 2 * (b - a) ^ 2 / 8) := by
      have heq : (fun z ↦ Real.exp ((lam / (M : ℝ)) * ((∫ y, ℓ h y ∂P_X) - ℓ h z))) =
          fun z ↦ Real.exp ((lam / (M : ℝ)) * ∫ y, ℓ h y ∂P_X) *
            Real.exp ((-lam / (M : ℝ)) * ℓ h z) := by
        ext z; rw [← Real.exp_add]; congr 1; ring
      rw [heq, integral_const_mul]
      have hhoef := InformationTheory.integral_exp_mul_le_of_mem_Icc (P := P_X)
        (hℓ_h_meas h).aemeasurable (ae_of_all P_X (hℓ_bdd h)) (-lam / (M : ℝ))
      calc Real.exp ((lam / (M : ℝ)) * ∫ y, ℓ h y ∂P_X) *
            ∫ z, Real.exp ((-lam / (M : ℝ)) * ℓ h z) ∂P_X
          ≤ Real.exp ((lam / (M : ℝ)) * ∫ y, ℓ h y ∂P_X) *
              Real.exp ((-lam / (M : ℝ)) * ∫ y, ℓ h y ∂P_X +
                (-lam / (M : ℝ)) ^ 2 * (b - a) ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left hhoef (Real.exp_pos _).le
        _ = Real.exp ((lam / (M : ℝ)) ^ 2 * (b - a) ^ 2 / 8) := by
            rw [← Real.exp_add]; congr 1; ring
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hvar_eq : (M : ℝ) * ((lam / (M : ℝ)) ^ 2 * (b - a) ^ 2 / 8) = psi := by
      dsimp [psi]; field_simp [hM_ne]
    exact (integral_exp_empiricalExpectation_sub_le P_X hM (hℓ_h_meas h) h1).trans_eq
      (congrArg Real.exp hvar_eq)
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_master_exponential P hΔ_meas hΔ_bdd hlam hpsi hδ
  refine ⟨E, hE_meas, hE_prob, fun S hS Q _ hkl wStar ↦ ?_⟩
  have hbd := hE_bd S hS Q hkl
  dsimp [Δ, psi] at hbd
  rw [integral_sub_empirical_eq P_X hM hℓ hℓ_bdd Q S] at hbd
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hrhs : ((klDiv Q P).toReal + lam ^ 2 * (b - a) ^ 2 / (8 * (M : ℝ)) +
      Real.log (1 / δ)) / lam =
      lam * (b - a) ^ 2 / (8 * (M : ℝ)) + (1 / lam) * Real.log (1 / δ) +
        (1 / lam) * (klDiv Q P).toReal := by
    field_simp [hlam.ne', hM_ne]
    ring
  linarith [hbd, hrhs]

/-- **Expected-sharpness PAC-Bayes bound** (Theorem `thm:pac`, `paper.tex:312-321`):
for any jointly measurable loss `ℓ : ℋ → α → ℝ` taking values in `[a, b]` with range `b - a ≤ 2`
(in particular any `[0, 1]`-bounded loss), sample size `M > 0`, inverse temperature `lam > 0`, and
`δ > 0`, with probability at least `1 - δ` over an i.i.d. sample `S : Fin M → α`, simultaneously
for every posterior `Q` with `klDiv Q P ≠ ∞` and every `wStar : ℋ`,
`L_true(Q) ≤ L_S(w*) + lam / (2 * M) + (1 / lam) * log (1 / δ) + (L_S(Q) - L_S(w*)) +
  (1 / lam) * KL(Q ‖ P)`. -/
theorem pacBayes_expected_sharpness_bound
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {M : ℕ} (hM : 0 < M)
    {ℓ : ℋ → α → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {a b : ℝ} (hℓ_bdd : ∀ h z, ℓ h z ∈ Set.Icc a b) (hrange : b - a ≤ 2)
    {lam : ℝ} (hlam : 0 < lam)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set (Fin M → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin M ↦ P_X).real E ∧
      ∀ S ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ → ∀ wStar : ℋ,
        (∫ w, (∫ z, ℓ w z ∂P_X) ∂Q) ≤
          empiricalExpectation S (ℓ wStar) + lam / (2 * (M : ℝ)) +
            (1 / lam) * Real.log (1 / δ) +
            ((∫ w, empiricalExpectation S (ℓ w) ∂Q) - empiricalExpectation S (ℓ wStar)) +
            (1 / lam) * (klDiv Q P).toReal := by
  obtain ⟨h₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  obtain ⟨z₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure P_X
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr ((hℓ_bdd h₀ z₀).1.trans (hℓ_bdd h₀ z₀).2)
  have hsq : (b - a) ^ 2 ≤ 4 := by nlinarith
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hvar : lam * (b - a) ^ 2 / (8 * (M : ℝ)) ≤ lam / (2 * (M : ℝ)) := by
    have h1 : lam * (b - a) ^ 2 ≤ lam * 4 := mul_le_mul_of_nonneg_left hsq hlam.le
    have h2 : lam * (b - a) ^ 2 / (8 * (M : ℝ)) ≤ lam * 4 / (8 * (M : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    refine h2.trans_eq ?_
    field_simp [hM_pos.ne']
    ring
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_expected_sharpness_bound_Icc P P_X hM hℓ hℓ_bdd hlam hδ
  refine ⟨E, hE_meas, hE_prob, fun S hS Q _ hkl wStar ↦ ?_⟩
  linarith [hE_bd S hS Q hkl wStar, hvar]

/-! ### Expected Sharpness of a Quadratic Loss -/

/-- **Quadratic expected-sharpness identity** (`eq:trace_hess_pac`, `paper.tex:327`):
for any quadratic loss `L(w) = c + ⟪g, w - w*⟫_ℝ + (1/2) * ⟪w - w*, H (w - w*)⟫_ℝ` on `ℝ^d`
and any centered isotropic random perturbation `ζ : Ω → Euc d` with coordinate covariance
`𝔼[ζ_i ζ_j] = s^2 δ_{ij}`, the expected sharpness equals `(s^2 / 2) * Tr(H)`. -/
theorem expected_sharpness_quadratic_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Euc d → ℝ} {wStar g : Euc d} {c s : ℝ} {H : Euc d →L[ℝ] Euc d}
    (hL : ∀ w : Euc d,
      L w = c + ⟪g, w - wStar⟫_ℝ + (1 / 2 : ℝ) * ⟪w - wStar, H (w - wStar)⟫_ℝ)
    {ζ : Ω → Euc d}
    (hζ_int : ∀ i : Fin d, Integrable (fun ω ↦ ζ ω i) μ)
    (hζ_mean : ∀ i : Fin d, ∫ ω, ζ ω i ∂μ = 0)
    (hζ_mul_int : ∀ i j : Fin d, Integrable (fun ω ↦ ζ ω i * ζ ω j) μ)
    (hζ_cov : ∀ i j : Fin d, ∫ ω, ζ ω i * ζ ω j ∂μ = if i = j then s ^ 2 else 0) :
    (∫ ω, L (wStar + ζ ω) ∂μ) - L wStar =
      (s ^ 2 / 2) * LinearMap.trace ℝ (Euc d) H.toLinearMap := by
  let e : OrthonormalBasis (Fin d) ℝ (Euc d) := EuclideanSpace.basisFun (Fin d) ℝ
  have hLw : L wStar = c := by simp [hL]
  have hL_shift : ∀ ω, L (wStar + ζ ω) = c + ⟪g, ζ ω⟫_ℝ + (1 / 2 : ℝ) * ⟪ζ ω, H (ζ ω)⟫_ℝ := by
    intro ω
    simpa [add_sub_cancel_left] using hL (wStar + ζ ω)
  have hlin_eq : ∀ ω, ⟪g, ζ ω⟫_ℝ = ∑ i : Fin d, g i * ζ ω i := fun ω ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hlin_int : Integrable (fun ω ↦ ⟪g, ζ ω⟫_ℝ) μ := by
    simp_rw [hlin_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hζ_int i).const_mul (g i)
  have hlin_zero : ∫ ω, ⟪g, ζ ω⟫_ℝ ∂μ = 0 := by
    simp_rw [hlin_eq]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hζ_int i).const_mul (g i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, hζ_mean i, mul_zero]
  have hquad_eq : ∀ ω, ⟪ζ ω, H (ζ ω)⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, ⟪e i, H (e j)⟫_ℝ * (ζ ω i * ζ ω j) := fun ω ↦ by
    have hrep : ζ ω = ∑ i : Fin d, (ζ ω i) • e i := by
      simpa [e, EuclideanSpace.inner_single_left] using (e.sum_repr' (ζ ω)).symm
    conv_lhs => rw [hrep]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have hquad_int : Integrable (fun ω ↦ ⟪ζ ω, H (ζ ω)⟫_ℝ) μ := by
    simp_rw [hquad_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (hζ_mul_int i j).const_mul ⟪e i, H (e j)⟫_ℝ
  have hquad_val : ∫ ω, ⟪ζ ω, H (ζ ω)⟫_ℝ ∂μ =
      s ^ 2 * LinearMap.trace ℝ (Euc d) H.toLinearMap := by
    simp_rw [hquad_eq]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (hζ_mul_int i j).const_mul ⟪e i, H (e j)⟫_ℝ]
    have hsum_eq :
        (∑ i : Fin d, ∫ ω, ∑ j : Fin d, ⟪e i, H (e j)⟫_ℝ * (ζ ω i * ζ ω j) ∂μ) =
          s ^ 2 * ∑ i : Fin d, ⟪e i, H (e i)⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hζ_mul_int i j).const_mul ⟪e i, H (e j)⟫_ℝ]
      have hinner : ∀ j : Fin d,
          ∫ ω, ⟪e i, H (e j)⟫_ℝ * (ζ ω i * ζ ω j) ∂μ =
            if i = j then ⟪e i, H (e j)⟫_ℝ * s ^ 2 else 0 := fun j ↦ by
        rw [integral_const_mul, hζ_cov i j]
        split_ifs <;> ring
      simp_rw [hinner]
      simp [mul_comm]
    rw [hsum_eq, LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, e.repr_apply_apply]
  have hcl_int : Integrable (fun ω ↦ c + ⟪g, ζ ω⟫_ℝ) μ := (integrable_const c).add hlin_int
  have hq2_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * ⟪ζ ω, H (ζ ω)⟫_ℝ) μ :=
    hquad_int.const_mul (1 / 2 : ℝ)
  simp_rw [hL_shift]
  rw [integral_add hcl_int hq2_int, integral_add (integrable_const c) hlin_int, integral_const,
    integral_const_mul, hlin_zero, hquad_val, hLw]
  simp only [probReal_univ, one_smul]
  ring

/-- Specialization of `expected_sharpness_quadratic_eq` to symmetric centered Bernoulli noise
`IsSymmetricBernoulliNoise μ σ ξ` at any step `n`. -/
theorem expected_sharpness_quadratic_bernoulli {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ)
    {L : Euc d → ℝ} {wStar g : Euc d} {c : ℝ} {H : Euc d →L[ℝ] Euc d}
    (hL : ∀ w : Euc d,
      L w = c + ⟪g, w - wStar⟫_ℝ + (1 / 2 : ℝ) * ⟪w - wStar, H (w - wStar)⟫_ℝ) :
    (∫ ω, L (wStar + ξ n ω) ∂μ) - L wStar =
      (σ ^ 2 / 2) * LinearMap.trace ℝ (Euc d) H.toLinearMap := by
  refine expected_sharpness_quadratic_eq hL (fun i ↦ hξ.integrable_coord n i)
    (fun i ↦ hξ.integral_coord_eq_zero n i) ?_ ?_
  · intro i j
    refine Integrable.of_bound
      ((hξ.measurable_coord n i).mul (hξ.measurable_coord n j)).aestronglyMeasurable (|σ| * |σ|) ?_
    filter_upwards [hξ.ae_coord_abs n i, hξ.ae_coord_abs n j] with ω hi hj
    simp [Real.norm_eq_abs, hi, hj]
  · intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← sq]
      exact hξ.integral_coord_sq n i
    · simp only [hij, ↓reduceIte]
      exact hξ.integral_coord_mul_eq_zero (by simp [hij])

/-! ### Non-Vacuity Witness -/

private lemma isProbabilityMeasure_twoPoint_bool {p q : ℝ≥0} (hpq : p + q = 1) :
    IsProbabilityMeasure (p • Measure.dirac true + q • Measure.dirac false) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, hpq, ENNReal.coe_one]

/-- **Non-vacuity witness** for `pacBayes_expected_sharpness_bound`: on `Bool`, there exist
distinct non-uniform probability measures `P ≠ Q`, a data law `P_X`, and a non-constant
`[0, 1]`-bounded measurable loss `ℓ` such that `klDiv Q P` is finite and strictly positive and
there is a nonempty high-probability event `E` on `Fin 4 → Bool` where the expected-sharpness
PAC-Bayes bound holds simultaneously for every reference parameter `wStar : Bool`. -/
theorem exists_pacBayes_expected_sharpness_witness :
    ∃ (P Q P_X : Measure Bool) (ℓ : Bool → Bool → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsProbabilityMeasure P_X ∧
      P ≠ Q ∧ klDiv Q P ≠ ∞ ∧ 0 < (klDiv Q P).toReal ∧
      Measurable (Function.uncurry ℓ) ∧ (∀ h z, ℓ h z ∈ Set.Icc (0 : ℝ) 1) ∧
      ℓ true true ≠ ℓ true false ∧
      ∃ E : Set (Fin 4 → Bool), MeasurableSet E ∧
        3 / 4 ≤ (Measure.pi fun _ : Fin 4 ↦ P_X).real E ∧ E.Nonempty ∧
        ∀ S ∈ E, ∀ wStar : Bool,
          (∫ w, (∫ z, ℓ w z ∂P_X) ∂Q) ≤
            empiricalExpectation S (ℓ wStar) + (2 : ℝ) / (2 * (4 : ℕ)) +
              (1 / (2 : ℝ)) * Real.log (1 / (1 / 4 : ℝ)) +
              ((∫ w, empiricalExpectation S (ℓ w) ∂Q) - empiricalExpectation S (ℓ wStar)) +
              (1 / (2 : ℝ)) * (klDiv Q P).toReal := by
  let P : Measure Bool := (1 / 3 : ℝ≥0) • Measure.dirac true + (2 / 3 : ℝ≥0) • Measure.dirac false
  let Q : Measure Bool := (2 / 3 : ℝ≥0) • Measure.dirac true + (1 / 3 : ℝ≥0) • Measure.dirac false
  let P_X : Measure Bool := (1 / 4 : ℝ≥0) • Measure.dirac true + (3 / 4 : ℝ≥0) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_twoPoint_bool (by norm_num)
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_twoPoint_bool (by norm_num)
  have hPX_prob : IsProbabilityMeasure P_X := isProbabilityMeasure_twoPoint_bool (by norm_num)
  have hPQ_ne : P ≠ Q := by
    intro heq
    have h1 := congr_arg (fun m : Measure Bool ↦ m.real {true}) heq
    simp [P, Q, Measure.real] at h1
    norm_num at h1
  have hP_pos : ∀ b : Bool, P {b} ≠ 0 := fun b ↦ by cases b <;> simp [P]
  have hkl_eq : klDiv Q P = ENNReal.ofReal
      ((∑ b : Bool, Q.real {b} * Real.log (Q.real {b} / P.real {b})) +
        P.real Set.univ - Q.real Set.univ) :=
    TauCeti.klDiv_eq_ofReal_sum_log_singleton hP_pos
  have hkl_ne_top : klDiv Q P ≠ ∞ := by
    rw [hkl_eq]
    exact ENNReal.ofReal_ne_top
  have hkl_pos : 0 < (klDiv Q P).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ hPQ_ne ?_) hkl_ne_top
    exact (klDiv_eq_zero_iff.mp h0).symm
  let ℓ : Bool → Bool → ℝ := fun h z ↦ if h == z then 0 else 1
  have hℓ_meas : Measurable (Function.uncurry ℓ) := Measurable.of_discrete
  have hℓ_bdd : ∀ h z, ℓ h z ∈ Set.Icc (0 : ℝ) 1 := fun h z ↦ by
    cases h <;> cases z <;> simp [ℓ]
  have hℓ_nonconst : ℓ true true ≠ ℓ true false := by simp [ℓ]
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_expected_sharpness_bound P P_X (M := 4) (by norm_num) hℓ_meas
      (a := 0) (b := 1) hℓ_bdd (by norm_num) (lam := 2) (by norm_num) (δ := 1 / 4) (by norm_num)
  have hE_prob' : 3 / 4 ≤ (Measure.pi fun _ : Fin 4 ↦ P_X).real E := by linarith
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hE_prob'
    norm_num at hE_prob'
  refine ⟨P, Q, P_X, ℓ, hP_prob, hQ_prob, hPX_prob, hPQ_ne, hkl_ne_top, hkl_pos,
    hℓ_meas, hℓ_bdd, hℓ_nonconst, E, hE_meas, hE_prob', hE_ne, ?_⟩
  exact fun S hS wStar ↦ hE_bd S hS Q hkl_ne_top wStar

end

end Papers.arxiv_2202_02831
