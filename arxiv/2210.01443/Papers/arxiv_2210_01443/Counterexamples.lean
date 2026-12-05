module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.GradientDescent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Counterexamples to the Literal Printed Statements of Lemmas 2 and 3

Compiling counterexamples to the literal printed statements of Lemma 2 and
Lemma 3 under standard Lean axioms for Kohler and Krzyżak (`arXiv:2210.01443`,
`main.tex`).

## Main declarations

* `not_literal_le2_without_input_bound`: without `|X_i^{(j)}| ≤ α_n`, Lemma 2 fails for every `c10`.
* `not_literal_le3_without_input_bound`: without `|X_i^{(j)}| ≤ α_n`, Lemma 3 fails for every `c11`.
* `not_literal_le3_abs_max`: even at `X_i = 0`, replacing `max |w₁| |w₂|` by literal
  `|max w₁ w₂|` allows arbitrarily large negative outer weights violating Lemma 3 for every `c11`.

## Formalization Notes

* Lemma 2 (`\label{le2}`, `main.tex` lines 1037–1064) and Lemma 3 (`\label{le3}`, lines 1075–1108)
  omit the input-domain hypothesis `|X_i^{(j)}| ≤ α_n`; without it, both bounds fail for every
  constant (`not_literal_le2_without_input_bound`, `not_literal_le3_without_input_bound`).
* Lemma 3 (`\label{le3}`, lines 1083–1094) prints `|max{w₁, w₂}| ≤ γ_n^*` and
  `|max{w₁, w₂}| ≤ B_n` instead of `max{|w₁|, |w₂|} ≤ γ_n^*` and `max{|w₁|, |w₂|} ≤ B_n`; even
  when `X_i = 0`, large negative outer weights satisfy the literal inequality while violating the
  Lipschitz conclusion for every constant (`not_literal_le3_abs_max`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter Metric Set Topology WithLp

section Counterexamples

private lemma inner_gradient_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {w : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f w)
    (idx : ι) :
    HasDerivAt (fun s : ℝ ↦ f (w + s • EuclideanSpace.single idx 1)) (gradient f w idx) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ w + s • EuclideanSpace.single idx (1 : ℝ))
      (EuclideanSpace.single idx 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single idx (1 : ℝ))).const_add w
  have heq : inner ℝ (gradient f w) (EuclideanSpace.single idx 1) = gradient f w idx := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
  rw [← heq, inner_gradient_left]
  exact (show HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • EuclideanSpace.single idx 1) by
    simpa using hf.hasFDerivAt).comp_hasDerivAt 0 hline

private lemma abs_deriv_single_le_norm_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {w : EuclideanSpace ℝ ι} {D : ℝ} (idx : ι)
    (hf : DifferentiableAt ℝ f w)
    (hD : HasDerivAt (fun s : ℝ ↦ f (w + s • EuclideanSpace.single idx 1)) D 0) :
    |D| ≤ ‖gradient f w‖ := by
  have hDeq : D = gradient f w idx := hD.unique (inner_gradient_single hf idx)
  rw [hDeq]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f w) idx

private lemma abs_deriv_single_sub_le_norm_gradient_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {w₁ w₂ : EuclideanSpace ℝ ι} {D₁ D₂ : ℝ} (idx : ι)
    (hf₁ : DifferentiableAt ℝ f w₁) (hf₂ : DifferentiableAt ℝ f w₂)
    (hD₁ : HasDerivAt (fun s : ℝ ↦ f (w₁ + s • EuclideanSpace.single idx 1)) D₁ 0)
    (hD₂ : HasDerivAt (fun s : ℝ ↦ f (w₂ + s • EuclideanSpace.single idx 1)) D₂ 0) :
    |D₁ - D₂| ≤ ‖gradient f w₁ - gradient f w₂‖ := by
  have h1 : D₁ = gradient f w₁ idx := hD₁.unique (inner_gradient_single hf₁ idx)
  have h2 : D₂ = gradient f w₂ idx := hD₂.unique (inner_gradient_single hf₂ idx)
  rw [h1, h2]
  simpa [PiLp.sub_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (gradient f w₁ - gradient f w₂) idx

private noncomputable def ceBaseWeights (a : ℝ) : ParallelDNNWeights 1 1 2 2 :=
  (EuclideanSpace.equiv (ParallelDNNIdx 1 1 2 2) ℝ).symm fun
    | .outer _ => a
    | .hidden 0 0 0 1 => 1
    | _ => 0

private lemma ceBaseWeights_outer (a : ℝ) (k : Fin 1) :
    ceBaseWeights a (.outer k) = a := rfl

private lemma ceBaseWeights_hidden (a : ℝ) (l : Fin 1) (k : Fin 1) (i : Fin 2) (j : Fin 3) :
    ceBaseWeights a (.hidden l k i j) =
      if i = 0 ∧ j = 1 then 1 else 0 := by
  fin_cases l; fin_cases k; fin_cases i <;> fin_cases j <;> rfl

private lemma ceBaseWeights_input (a : ℝ) (k : Fin 1) (i : Fin 2) (j : Fin 2) :
    ceBaseWeights a (.input k i j) = 0 := rfl

private lemma ceBaseWeights_norm_sq (a : ℝ) : ‖ceBaseWeights a‖ ^ 2 = 1 + a ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← (parallelDNNIdxEquiv 1 1 2 2).symm.sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ x : Fin 1 × Fin 2 × Fin 2,
      (ceBaseWeights a ((parallelDNNIdxEquiv 1 1 2 2).symm (.inl x))) ^ 2 = 0 :=
    Finset.sum_eq_zero fun ⟨k, i, j⟩ _ ↦ by
      change (ceBaseWeights a (.input k i j)) ^ 2 = 0
      simp [ceBaseWeights_input]
  have h2 : ∑ x : Fin 1 × Fin 1 × Fin 2 × Fin 3,
      (ceBaseWeights a ((parallelDNNIdxEquiv 1 1 2 2).symm (.inr (.inl x)))) ^ 2 = 1 := by
    have hrew : ∀ x : Fin 1 × Fin 1 × Fin 2 × Fin 3,
        ceBaseWeights a ((parallelDNNIdxEquiv 1 1 2 2).symm (.inr (.inl x))) =
          ceBaseWeights a (.hidden x.1 x.2.1 x.2.2.1 x.2.2.2) := fun _ ↦ rfl
    simp_rw [hrew, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [ceBaseWeights_hidden]
    norm_num
  have h3 : ∑ k : Fin 1,
      (ceBaseWeights a ((parallelDNNIdxEquiv 1 1 2 2).symm (.inr (.inr k)))) ^ 2 = a ^ 2 := by
    rw [Fin.sum_univ_one]
    change (ceBaseWeights a (.outer 0)) ^ 2 = a ^ 2
    rw [ceBaseWeights_outer]
  rw [h1, h2, h3]; ring

private lemma parallelDNN_ceBase_add_input (a s x0 : ℝ) :
    parallelDNN Real.sigmoid
        (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) 1)
        (EuclideanSpace.single 0 x0) =
      a * Real.sigmoid (Real.sigmoid (s * x0)) := by
  have hu_out : (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) (1 : ℝ) :
      ParallelDNNWeights 1 1 2 2) (.outer 0) = a := by simp [ceBaseWeights_outer]
  have hu_in01 : (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) (1 : ℝ) :
      ParallelDNNWeights 1 1 2 2) (.input 0 0 1) = s := by simp [ceBaseWeights_input]
  have hu_in00 : (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) (1 : ℝ) :
      ParallelDNNWeights 1 1 2 2) (.input 0 0 0) = 0 := by simp [ceBaseWeights_input]
  have hu_h01 : (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) (1 : ℝ) :
      ParallelDNNWeights 1 1 2 2) (.hidden 0 0 0 1) = 1 := by
    simp [ceBaseWeights_hidden]
  have hu_h02 : (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) (1 : ℝ) :
      ParallelDNNWeights 1 1 2 2) (.hidden 0 0 0 2) = 0 := by
    simp [ceBaseWeights_hidden]
  have hu_h00 : (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) (1 : ℝ) :
      ParallelDNNWeights 1 1 2 2) (.hidden 0 0 0 0) = 0 := by
    simp [ceBaseWeights_hidden]
  rw [parallelDNN_def, Fin.sum_univ_one, hu_out, parallelSubNet_of_pos _ _ _ (by decide)]
  rw [show (2 - 1 : ℕ) = 0 + 1 from rfl, parallelLayerAct_succ_of_lt _ _ _ (by decide)]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Fin.zero_eta, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, parallelLayerAct_zero]
  rw [hu_h01, hu_h02, hu_h00, hu_in01, hu_in00]
  simp

private lemma parallelDNN_ceBase_add_bias (a s : ℝ) :
    parallelDNN Real.sigmoid
        (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) 1) 0 =
      a * Real.sigmoid (Real.sigmoid s) := by
  have hu_out : (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) (1 : ℝ) :
      ParallelDNNWeights 1 1 2 2) (.outer 0) = a := by simp [ceBaseWeights_outer]
  have hu_in00 : (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) (1 : ℝ) :
      ParallelDNNWeights 1 1 2 2) (.input 0 0 0) = s := by simp [ceBaseWeights_input]
  have hu_in01 : (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) (1 : ℝ) :
      ParallelDNNWeights 1 1 2 2) (.input 0 0 1) = 0 := by simp [ceBaseWeights_input]
  have hu_h01 : (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) (1 : ℝ) :
      ParallelDNNWeights 1 1 2 2) (.hidden 0 0 0 1) = 1 := by
    simp [ceBaseWeights_hidden]
  have hu_h02 : (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) (1 : ℝ) :
      ParallelDNNWeights 1 1 2 2) (.hidden 0 0 0 2) = 0 := by
    simp [ceBaseWeights_hidden]
  have hu_h00 : (ceBaseWeights a + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) (1 : ℝ) :
      ParallelDNNWeights 1 1 2 2) (.hidden 0 0 0 0) = 0 := by
    simp [ceBaseWeights_hidden]
  rw [parallelDNN_def, Fin.sum_univ_one, hu_out, parallelSubNet_of_pos _ _ _ (by decide)]
  rw [show (2 - 1 : ℕ) = 0 + 1 from rfl, parallelLayerAct_succ_of_lt _ _ _ (by decide)]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Fin.zero_eta, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, parallelLayerAct_zero]
  rw [hu_h01, hu_h02, hu_h00, hu_in01, hu_in00]
  simp

private lemma hasDerivAt_sigmoid_sigmoid_mul (c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sigmoid (Real.sigmoid (c * s)))
      (Real.sigmoid (1 / 2) * (1 - Real.sigmoid (1 / 2)) * ((1 / 4 : ℝ) * c)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sigmoid (c * s)) ((1 / 4 : ℝ) * c) 0 := by
    have hs := (Real.hasDerivAt_sigmoid (c * 0)).comp 0 h1
    refine hs.congr_deriv ?_
    simp [Real.sigmoid_zero]
    norm_num
  have h3 := (Real.hasDerivAt_sigmoid (Real.sigmoid (c * 0))).comp 0 h2
  refine h3.congr_deriv ?_
  simp [Real.sigmoid_zero]

/-- Counterexample to the literal printed statement of Lemma 2: omitting the
input-domain bound `|X_i^{(j)}| ≤ α_n` makes the gradient bound fail for every constant `c10`,
even with `d = 1, r = 2 = 2d, L = 2, K = 1, n = 1, α_n = t_n = L_n = γStar = Bn = 1`. -/
theorem not_literal_le2_without_input_bound (c10 : ℝ) {c3 : ℝ} (hc3 : 0 ≤ c3) :
    ∃ (X : Fin 1 → EuclideanSpace ℝ (Fin 1)) (Y : Fin 1 → ℝ)
      (w v : ParallelDNNWeights 1 1 2 2),
      (∀ k : Fin 1, |w (.outer k)| ≤ 1) ∧
      (∀ (l : Fin (2 - 1)) (k : Fin 1) (i : Fin 2) (j : Fin (2 + 1)),
        |w (.hidden l k i j)| ≤ 1) ∧
      (∀ idx : ParallelDNNIdx 1 1 2 2,
        (w idx - v idx) ^ 2 ≤ (2 * (1 : ℝ) / 1) * max (regEmpRisk Real.sigmoid c3 X Y v) 1) ∧
      c10 * (1 : ℝ) ^ ((3 : ℝ) / 2) * (1 : ℝ) ^ (2 * 2) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 *
          Real.sqrt (((1 : ℝ) / 1) * max (regEmpRisk Real.sigmoid c3 X Y v) 1) <
        ‖gradient (regEmpRisk Real.sigmoid c3 X Y) w‖ := by
  let w := ceBaseWeights 1
  let κ := 2 * Real.sigmoid (1 / 2) *
    (Real.sigmoid (1 / 2) * (1 - Real.sigmoid (1 / 2)) * (1 / 4 : ℝ))
  have hs_pos : 0 < Real.sigmoid (1 / 2) := Real.sigmoid_pos _
  have hs_lt1 : Real.sigmoid (1 / 2) < 1 := Real.sigmoid_lt_one _
  have hκ : 0 < κ := by positivity
  let bound : ℝ := max c10 0 * Real.sqrt (max (Real.sigmoid (1 / 2) ^ 2 + c3) 1)
  let R : ℝ := (bound + 1) / κ
  let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 R
  let Y : Fin 1 → ℝ := fun _ ↦ 0
  refine ⟨X, Y, w, w, fun k ↦ by simp [w, ceBaseWeights_outer], fun l k i j ↦ ?_,
    fun idx ↦ ?_, ?_⟩
  · simp [w, ceBaseWeights_hidden]; split_ifs <;> norm_num
  · rw [sub_self, zero_pow two_ne_zero]; positivity
  · have hFw_val : regEmpRisk Real.sigmoid c3 X Y w = Real.sigmoid (1 / 2) ^ 2 + c3 := by
      have hdnn : parallelDNN Real.sigmoid w (X 0) = Real.sigmoid (1 / 2) := by
        simpa [w, X, Real.sigmoid_zero] using parallelDNN_ceBase_add_input 1 0 R
      rw [regEmpRisk_of_ne_zero _ one_ne_zero, Fin.sum_univ_one, Fin.sum_univ_one, hdnn,
        ceBaseWeights_outer]
      simp [Y]
    have hcurve : ∀ s : ℝ,
        regEmpRisk Real.sigmoid c3 X Y
            (w + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) 1) =
          (Real.sigmoid (Real.sigmoid (R * s))) ^ 2 + c3 := fun s ↦ by
      rw [regEmpRisk_of_ne_zero _ one_ne_zero, Fin.sum_univ_one, Fin.sum_univ_one]
      have hdnn : parallelDNN Real.sigmoid
            (w + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) 1) (X 0) =
          Real.sigmoid (Real.sigmoid (R * s)) := by
        simpa [w, X, mul_comm, one_mul] using parallelDNN_ceBase_add_input 1 s R
      have hout : ((w + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) (1 : ℝ) :
          ParallelDNNWeights 1 1 2 2) (.outer 0)) = 1 := by
        simp [w, ceBaseWeights_outer]
      rw [hdnn, hout]
      simp [Y, mul_comm]
    have hderiv_sq : HasDerivAt (fun s : ℝ ↦ (Real.sigmoid (Real.sigmoid (R * s))) ^ 2 + c3)
        (κ * R) 0 := by
      have hg := hasDerivAt_sigmoid_sigmoid_mul R
      have h0 : Real.sigmoid (Real.sigmoid (R * 0)) = Real.sigmoid (1 / 2) := by
        simp [Real.sigmoid_zero]
      have hp := (hg.pow 2).add (hasDerivAt_const (0 : ℝ) c3)
      refine hp.congr_deriv ?_
      rw [h0]; dsimp [κ]; ring
    have hderiv_risk : HasDerivAt
        (fun s : ℝ ↦ regEmpRisk Real.sigmoid c3 X Y
          (w + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) 1)) (κ * R) 0 := by
      rw [funext hcurve]; exact hderiv_sq
    have hnorm_ge := abs_deriv_single_le_norm_gradient (ParallelDNNIdx.input 0 0 1)
      (differentiable_regEmpRisk (contDiff_sigmoid.differentiable (by simp)) c3 X Y w) hderiv_risk
    have hκR_eq : κ * R = bound + 1 := mul_div_cancel₀ _ hκ.ne'
    have hκR_abs : |κ * R| = bound + 1 := by rw [hκR_eq, abs_of_nonneg (by positivity)]
    rw [hκR_abs] at hnorm_ge
    have hrhs_le : c10 * (1 : ℝ) ^ ((3 : ℝ) / 2) * (1 : ℝ) ^ (2 * 2) * (1 : ℝ) ^ 2 *
        (1 : ℝ) ^ 2 * Real.sqrt (((1 : ℝ) / 1) * max (regEmpRisk Real.sigmoid c3 X Y w) 1) ≤
        bound := by
      dsimp [bound]
      simp only [hFw_val, one_div, inv_one, one_mul, Real.one_rpow, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_right (le_max_left c10 0) (Real.sqrt_nonneg _)
    linarith

/-- Counterexample to the literal printed statement of Lemma 3 without the
input-domain bound `|X_i^{(j)}| ≤ α_n`: even when both literal `|max w₁ w₂| ≤ 1` and repaired
`max |w₁| |w₂| ≤ 1` hold, the gradient Lipschitz bound fails for every constant `c11`. -/
theorem not_literal_le3_without_input_bound (c11 : ℝ) {c3 : ℝ} :
    ∃ (X : Fin 1 → EuclideanSpace ℝ (Fin 1)) (Y : Fin 1 → ℝ)
      (w₁ w₂ v : ParallelDNNWeights 1 1 2 2),
      (∀ k : Fin 1, max |w₁ (.outer k)| |w₂ (.outer k)| ≤ 1) ∧
      (∀ (l : Fin (2 - 1)) (k : Fin 1) (i : Fin 2) (j : Fin (2 + 1)),
        max |w₁ (.hidden l k i j)| |w₂ (.hidden l k i j)| ≤ 1) ∧
      (∀ k : Fin 1, |max (w₁ (.outer k)) (w₂ (.outer k))| ≤ 1) ∧
      (∀ (l : Fin (2 - 1)) (k : Fin 1) (i : Fin 2) (j : Fin (2 + 1)),
        |max (w₁ (.hidden l k i j)) (w₂ (.hidden l k i j))| ≤ 1) ∧
      ‖w₂ - v‖ ^ 2 ≤ 8 * ((1 : ℝ) / 1) * max (regEmpRisk Real.sigmoid c3 X Y v) 1 ∧
      c11 * max (Real.sqrt (regEmpRisk Real.sigmoid c3 X Y v)) 1 * (1 : ℝ) ^ 2 *
          (1 : ℝ) ^ (3 * 2 - 1) * (1 : ℝ) ^ 3 * (1 : ℝ) ^ ((3 : ℝ) / 2) *
          Real.sqrt ((1 : ℝ) / 1) * ‖w₁ - w₂‖ <
        ‖gradient (regEmpRisk Real.sigmoid c3 X Y) w₁ -
          gradient (regEmpRisk Real.sigmoid c3 X Y) w₂‖ := by
  let w₁ := ceBaseWeights 1
  let w₂ : ParallelDNNWeights 1 1 2 2 := 0
  let κ := 2 * (1 - Real.sigmoid (1 / 2)) *
    (Real.sigmoid (1 / 2) * (1 - Real.sigmoid (1 / 2)) * (1 / 4 : ℝ))
  have hs_pos : 0 < Real.sigmoid (1 / 2) := Real.sigmoid_pos _
  have hs_lt1 : Real.sigmoid (1 / 2) < 1 := Real.sigmoid_lt_one _
  have hκ : 0 < κ := by positivity
  let R : ℝ := (2 * max c11 0 + 1) / κ
  let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 R
  let Y : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨X, Y, w₁, w₂, w₂, fun k ↦ by simp [w₁, w₂, ceBaseWeights_outer],
    fun l k i j ↦ ?_, fun k ↦ by simp [w₁, w₂, ceBaseWeights_outer], fun l k i j ↦ ?_,
    by simp [w₂], ?_⟩
  · simp [w₁, w₂, ceBaseWeights_hidden]; split_ifs <;> norm_num
  · simp [w₁, w₂, ceBaseWeights_hidden]; split_ifs <;> norm_num
  · have hFw₂_val : regEmpRisk Real.sigmoid c3 X Y w₂ = 1 := by
      rw [regEmpRisk_of_ne_zero _ one_ne_zero, Fin.sum_univ_one]
      simp [w₂, Y]
    have hcurve₁ : ∀ s : ℝ,
        regEmpRisk Real.sigmoid c3 X Y
            (w₁ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) 1) =
          (1 - Real.sigmoid (Real.sigmoid (R * s))) ^ 2 + c3 := fun s ↦ by
      rw [regEmpRisk_of_ne_zero _ one_ne_zero, Fin.sum_univ_one, Fin.sum_univ_one]
      have hdnn : parallelDNN Real.sigmoid
            (w₁ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) 1) (X 0) =
          Real.sigmoid (Real.sigmoid (R * s)) := by
        simpa [w₁, X, mul_comm, one_mul] using parallelDNN_ceBase_add_input 1 s R
      have hout : ((w₁ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) (1 : ℝ) :
          ParallelDNNWeights 1 1 2 2) (.outer 0)) = 1 := by
        simp [w₁, ceBaseWeights_outer]
      rw [hdnn, hout]
      simp [Y]
    have hcurve₂ : ∀ s : ℝ,
        regEmpRisk Real.sigmoid c3 X Y
            (w₂ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) 1) = 1 :=
      fun s ↦ by
        rw [regEmpRisk_of_ne_zero _ one_ne_zero, Fin.sum_univ_one, Fin.sum_univ_one]
        have hout : ∀ k : Fin 1,
            ((w₂ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) (1 : ℝ) :
              ParallelDNNWeights 1 1 2 2) (.outer k)) = 0 :=
          fun k ↦ by fin_cases k; simp [w₂]
        rw [parallelDNN_eq_zero_of_outer_eq_zero _ hout, hout 0]
        simp [Y]
    have hD₁ : HasDerivAt
        (fun s : ℝ ↦ regEmpRisk Real.sigmoid c3 X Y
          (w₁ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) 1)) (-(κ * R)) 0 := by
      have hg := hasDerivAt_sigmoid_sigmoid_mul R
      have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hg
      have hsq := (hsub.pow 2).add (hasDerivAt_const (0 : ℝ) c3)
      have h0 : Real.sigmoid (Real.sigmoid (R * 0)) = Real.sigmoid (1 / 2) := by
        simp [Real.sigmoid_zero]
      rw [funext hcurve₁]
      refine hsq.congr_deriv ?_
      simp only [Pi.sub_apply, h0]; dsimp [κ]; ring
    have hD₂ : HasDerivAt
        (fun s : ℝ ↦ regEmpRisk Real.sigmoid c3 X Y
          (w₂ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 1) 1)) 0 0 := by
      rw [funext hcurve₂]; exact hasDerivAt_const 0 1
    have hnorm_ge := abs_deriv_single_sub_le_norm_gradient_sub (ParallelDNNIdx.input 0 0 1)
      (differentiable_regEmpRisk (contDiff_sigmoid.differentiable (by simp)) c3 X Y w₁)
      (differentiable_regEmpRisk (contDiff_sigmoid.differentiable (by simp)) c3 X Y w₂) hD₁ hD₂
    have hκR : |-(κ * R) - 0| = 2 * max c11 0 + 1 := by
      rw [sub_zero, abs_neg, mul_div_cancel₀ _ hκ.ne', abs_of_nonneg (by positivity)]
    have hw_norm_le : ‖w₁ - w₂‖ ≤ 2 := by
      rw [sub_zero, ← sq_le_sq₀ (norm_nonneg _) zero_le_two, ceBaseWeights_norm_sq]
      norm_num
    rw [hκR] at hnorm_ge
    have hrhs_le : c11 * max (Real.sqrt (regEmpRisk Real.sigmoid c3 X Y w₂)) 1 * (1 : ℝ) ^ 2 *
        (1 : ℝ) ^ (3 * 2 - 1) * (1 : ℝ) ^ 3 * (1 : ℝ) ^ ((3 : ℝ) / 2) *
        Real.sqrt ((1 : ℝ) / 1) * ‖w₁ - w₂‖ ≤ 2 * max c11 0 := by
      simp only [hFw₂_val, Real.sqrt_one, max_self, one_div_one, Real.one_rpow, one_pow, mul_one]
      exact (mul_le_mul_of_nonneg_right (le_max_left c11 0) (norm_nonneg _)).trans
        (by linarith [mul_le_mul_of_nonneg_left hw_norm_le (le_max_right c11 0)])
    linarith

/-- Counterexample to the literal `|max{w₁, w₂}|` hypothesis printed in Lemma 3:
even when all inputs are `X_i = 0` (`|X_i^{(j)}| ≤ 1`), large negative outer weights satisfy
`|max(w₁ idx)(w₂ idx)| ≤ 1` while the gradient difference grows quadratically in `M` versus a
linearly growing RHS `c11 * ‖w₁ - w₂‖`. -/
theorem not_literal_le3_abs_max (c11 : ℝ) {c3 : ℝ} :
    ∃ (X : Fin 1 → EuclideanSpace ℝ (Fin 1)) (Y : Fin 1 → ℝ)
      (w₁ w₂ v : ParallelDNNWeights 1 1 2 2),
      (∀ (i : Fin 1) (j : Fin 1), |X i j| ≤ 1) ∧
      (∀ k : Fin 1, |max (w₁ (.outer k)) (w₂ (.outer k))| ≤ 1) ∧
      (∀ (l : Fin (2 - 1)) (k : Fin 1) (i : Fin 2) (j : Fin (2 + 1)),
        |max (w₁ (.hidden l k i j)) (w₂ (.hidden l k i j))| ≤ 1) ∧
      (∀ (k : Fin 1) (i : Fin 2) (j : Fin (1 + 1)),
        |max (w₁ (.input k i j)) (w₂ (.input k i j))| ≤ 1) ∧
      ‖w₂ - v‖ ^ 2 ≤ 8 * ((1 : ℝ) / 1) * max (regEmpRisk Real.sigmoid c3 X Y v) 1 ∧
      c11 * max (Real.sqrt (regEmpRisk Real.sigmoid c3 X Y v)) 1 * (1 : ℝ) ^ 2 *
          (1 : ℝ) ^ (3 * 2 - 1) * (1 : ℝ) ^ 3 * (1 : ℝ) ^ ((3 : ℝ) / 2) *
          Real.sqrt ((1 : ℝ) / 1) * ‖w₁ - w₂‖ <
        ‖gradient (regEmpRisk Real.sigmoid c3 X Y) w₁ -
          gradient (regEmpRisk Real.sigmoid c3 X Y) w₂‖ := by
  let κ := 2 * Real.sigmoid (1 / 2) *
    (Real.sigmoid (1 / 2) * (1 - Real.sigmoid (1 / 2)) * (1 / 4 : ℝ))
  have hs_pos : 0 < Real.sigmoid (1 / 2) := Real.sigmoid_pos _
  have hs_lt1 : Real.sigmoid (1 / 2) < 1 := Real.sigmoid_lt_one _
  have hκ : 0 < κ := by positivity
  let M : ℝ := max 1 ((2 * max c11 0 + 1) / κ)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  let w₁ := ceBaseWeights (-M)
  let w₂ : ParallelDNNWeights 1 1 2 2 := 0
  let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := 0
  let Y : Fin 1 → ℝ := fun _ ↦ 0
  refine ⟨X, Y, w₁, w₂, w₂, fun _ _ ↦ by simp [X], fun k ↦ ?_, fun l k i j ↦ ?_,
    fun k i j ↦ by simp [w₁, w₂, ceBaseWeights_input], by simp [w₂], ?_⟩
  · simp [w₁, w₂, ceBaseWeights_outer, max_eq_right (by linarith : -M ≤ 0)]
  · simp [w₁, w₂, ceBaseWeights_hidden]; split_ifs <;> norm_num
  · have hFw₂_val : regEmpRisk Real.sigmoid c3 X Y w₂ = 0 := by
      rw [regEmpRisk_of_ne_zero _ one_ne_zero, Fin.sum_univ_one]
      simp [w₂, Y]
    have hcurve₁ : ∀ s : ℝ,
        regEmpRisk Real.sigmoid c3 X Y
            (w₁ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) 1) =
          M ^ 2 * (Real.sigmoid (Real.sigmoid s)) ^ 2 + c3 * M ^ 2 := fun s ↦ by
      rw [regEmpRisk_of_ne_zero _ one_ne_zero, Fin.sum_univ_one, Fin.sum_univ_one]
      have hdnn : parallelDNN Real.sigmoid
            (w₁ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) 1) (X 0) =
          -M * Real.sigmoid (Real.sigmoid s) := by
        simpa [w₁, X] using parallelDNN_ceBase_add_bias (-M) s
      have hout : ((w₁ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) (1 : ℝ) :
          ParallelDNNWeights 1 1 2 2) (.outer 0)) = -M := by
        simp [w₁, ceBaseWeights_outer]
      rw [hdnn, hout]
      simp [Y]; ring
    have hcurve₂ : ∀ s : ℝ,
        regEmpRisk Real.sigmoid c3 X Y
            (w₂ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) 1) = 0 :=
      fun s ↦ by
        rw [regEmpRisk_of_ne_zero _ one_ne_zero, Fin.sum_univ_one, Fin.sum_univ_one]
        have hout : ∀ k : Fin 1,
            ((w₂ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) (1 : ℝ) :
              ParallelDNNWeights 1 1 2 2) (.outer k)) = 0 :=
          fun k ↦ by fin_cases k; simp [w₂]
        rw [parallelDNN_eq_zero_of_outer_eq_zero _ hout, hout 0]
        simp [Y]
    have hD₁ : HasDerivAt
        (fun s : ℝ ↦ regEmpRisk Real.sigmoid c3 X Y
          (w₁ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) 1)) (κ * M ^ 2) 0 := by
      have hg : HasDerivAt (fun s : ℝ ↦ Real.sigmoid (Real.sigmoid (1 * s)))
          (Real.sigmoid (1 / 2) * (1 - Real.sigmoid (1 / 2)) * (1 / 4 : ℝ)) 0 := by
        simpa using hasDerivAt_sigmoid_sigmoid_mul 1
      have hg' : HasDerivAt (fun s : ℝ ↦ Real.sigmoid (Real.sigmoid s))
          (Real.sigmoid (1 / 2) * (1 - Real.sigmoid (1 / 2)) * (1 / 4 : ℝ)) 0 := by
        simpa [one_mul] using hg
      have hsq := ((hg'.pow 2).const_mul (M ^ 2)).add (hasDerivAt_const (0 : ℝ) (c3 * M ^ 2))
      have h0 : Real.sigmoid (Real.sigmoid 0) = Real.sigmoid (1 / 2) := by simp [Real.sigmoid_zero]
      rw [funext hcurve₁]
      refine hsq.congr_deriv ?_
      rw [h0]; dsimp [κ]; ring
    have hD₂ : HasDerivAt
        (fun s : ℝ ↦ regEmpRisk Real.sigmoid c3 X Y
          (w₂ + s • EuclideanSpace.single (ParallelDNNIdx.input 0 0 0) 1)) 0 0 := by
      rw [funext hcurve₂]; exact hasDerivAt_const 0 0
    have hnorm_ge := abs_deriv_single_sub_le_norm_gradient_sub (ParallelDNNIdx.input 0 0 0)
      (differentiable_regEmpRisk (contDiff_sigmoid.differentiable (by simp)) c3 X Y w₁)
      (differentiable_regEmpRisk (contDiff_sigmoid.differentiable (by simp)) c3 X Y w₂) hD₁ hD₂
    have hw_norm_le : ‖w₁ - w₂‖ ≤ 2 * M := by
      rw [sub_zero, ← sq_le_sq₀ (norm_nonneg _) (by positivity), ceBaseWeights_norm_sq, neg_sq]
      nlinarith
    have hκM2 : |κ * M ^ 2 - 0| = κ * M ^ 2 := by rw [sub_zero, abs_of_nonneg (by positivity)]
    have hquad_gt : 2 * max c11 0 * M < κ * M ^ 2 := by
      have hlin : (2 * max c11 0 + 1) ≤ κ * M :=
        (div_le_iff₀' hκ).mp (le_max_right 1 _)
      nlinarith
    have hrhs_le : c11 * max (Real.sqrt (regEmpRisk Real.sigmoid c3 X Y w₂)) 1 * (1 : ℝ) ^ 2 *
        (1 : ℝ) ^ (3 * 2 - 1) * (1 : ℝ) ^ 3 * (1 : ℝ) ^ ((3 : ℝ) / 2) *
        Real.sqrt ((1 : ℝ) / 1) * ‖w₁ - w₂‖ ≤ 2 * max c11 0 * M := by
      simp only [hFw₂_val, Real.sqrt_zero, max_eq_right zero_le_one, one_div_one, Real.sqrt_one,
        Real.one_rpow, one_pow, mul_one]
      exact (mul_le_mul_of_nonneg_right (le_max_left c11 0) (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hw_norm_le (le_max_right c11 0)).trans_eq (by ring))
    rw [hκM2] at hnorm_ge
    linarith

end Counterexamples

end Papers.arxiv_2210_01443

end
