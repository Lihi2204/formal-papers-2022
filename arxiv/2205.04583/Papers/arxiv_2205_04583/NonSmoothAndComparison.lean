module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Simon Lacoste-Julien,
   Nicolas Loizou, "Dynamics of SGD with Stochastic Polyak Stepsizes: Truly Adaptive Variants
   and Convergence to Exact Solution", arXiv:2205.04583, https://arxiv.org/abs/2205.04583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04583.LowerBoundSPS
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Convex.Jensen

/-!
# Non-Smooth DecSPS-NS and Comparison with Asi–Duchi Adaptive Stepsizes

This module formalizes the non-smooth extension `DecSPS-NS` (Section 5.3 and Appendix E) and
the theoretical comparison with the lower-truncated adaptive stochastic Polyak method of Asi and
Duchi (Appendix A.1) in `arXiv:2205.04583v5`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_04583.decSPSNSStepVal`, `Papers.arxiv_2205_04583.decSPSNSState`,
  `Papers.arxiv_2205_04583.decSPSNSIter`, `Papers.arxiv_2205_04583.decSPSNSStepsize`:
  clamped non-smooth decreasing stochastic Polyak stepsize, iterate recursion, and
  `dependsOnlyBefore` measurability lemmas.
* `Papers.arxiv_2205_04583.batchGrad_mem_subdifferential_batchObj`: mini-batch subdifferential
  closure.
* `Papers.arxiv_2205_04583.decSPSNSStepsize_bounds`,
  `Papers.arxiv_2205_04583.decSPSNSStepsize_antitone`,
  `Papers.arxiv_2205_04583.decSPSNSStepsize_pos`: sandwich bounds
  `c_0 * γ_l / c_k ≤ γ_k ≤ c_0 * γ_b / c_k`, antitonicity `γ_{k+1} ≤ γ_k`, and positivity.
* `Papers.arxiv_2205_04583.decSPSNS_bounded_domain_convex_rate_tight`,
  `Papers.arxiv_2205_04583.decSPSNS_bounded_domain_convex_rate`,
  `Papers.arxiv_2205_04583.decSPSNS_bounded_domain_convex_rate_componentwise`,
  `Papers.arxiv_2205_04583.decSPSNS_sqrt_convex_rate`: tight and paper `O(1 / K)` and
  `O(1 / √K)` convex subgradient rates under bounded iterates and subgradients.
* `Papers.arxiv_2205_04583.asiDuchiStepsize`, `Papers.arxiv_2205_04583.asiDuchiStep`,
  `Papers.arxiv_2205_04583.asiDuchiIter`, `Papers.arxiv_2205_04583.norm_asiDuchiStep_sub_sq_le`:
  Asi–Duchi stepsize, iterate recursion, and deterministic interpolation bound.
* `Papers.arxiv_2205_04583.asiDuchi_sharp_growth_product_bound`,
  `Papers.arxiv_2205_04583.asiDuchi_sharp_growth_geometric_of_nonpos`,
  `Papers.arxiv_2205_04583.asiDuchi_sharp_growth_tendsto_zero`,
  `Papers.arxiv_2205_04583.asiDuchi_quad_growth_product_bound`,
  `Papers.arxiv_2205_04583.asiDuchi_quad_growth_geometric_of_nonpos`,
  `Papers.arxiv_2205_04583.asiDuchi_quad_growth_tendsto_zero`: product, geometric (`β ≤ 0`), and
  asymptotic (`β < 1` sharp growth, `β ≤ 1` quadratic growth) convergence theorems.
* `Papers.arxiv_2205_04583.exists_counterexample_decSPSNS_gamma_l_ge_gamma_b`,
  `Papers.arxiv_2205_04583.exists_counterexample_lemma_easy_bounds_NS_direction`,
  `Papers.arxiv_2205_04583.asiDuchi_printed_quartic_counterexample`,
  `Papers.arxiv_2205_04583.asiDuchi_beta_gt_one_counterexample`: counterexamples to source
  misprints in Section 5.3, Appendix E, and Appendix A.1.

## Source correspondence

* Section 5.3 (, `\tag{DecSPS-NS}`,
  ), Appendix E, and Appendix A.1 in
  `neurips_2022.tex` (`arXiv:2205.04583v5`).

## Formalization Notes

* Section 5.3 writes `\gamma_\ell \ge \gamma_b` instead of
  `\gamma_\ell \le \gamma_b` (`exists_counterexample_decSPSNS_gamma_l_ge_gamma_b`).
* Appendix E writes `\gamma_{k-1} \le \gamma_k` instead of
  `\gamma_k \le \gamma_{k-1}` (`exists_counterexample_lemma_easy_bounds_NS_direction`); Appendix E.2
  prints `c_K` instead of `c_{K-1}` and drops `1 / 2` from `2[f_{S_k}(x^k) - f_{S_k}(x^*)]`.
* Appendix A.1 states sharp growth for globally differentiable losses
  (contradicting shared minimizers `f_S(x^*) = 0` on nontrivial spaces unless relaxed to convex
  subdifferentiability);  prints `\gamma_0 \alpha` for `\lambda_0 \alpha`;
   prints `(f_S(x) - f_S^*)^2` for `f_S(x) - f_S^*`
  (`asiDuchi_printed_quartic_counterexample`);  claims
  `\beta \in (-\infty, \infty)` instead of `\beta \le 1` (`asiDuchi_beta_gt_one_counterexample`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2205_04583

/-! ### Non-smooth DecSPS-NS definitions and measurability -/

section DecSPSNSDefs

/-- Previous scaling coefficient `c_{k-1}` for `DecSPS-NS`, initialized with `c_{-1} = c 0`. -/
def decSPNSCPrev (c : ℕ → ℝ) (k : ℕ) : ℝ := if k = 0 then c 0 else c (k - 1)
/-- Defining formula for `Papers.arxiv_2205_04583.decSPNSCPrev`. -/
theorem decSPNSCPrev_def (c : ℕ → ℝ) (k : ℕ) :
    decSPNSCPrev c k = if k = 0 then c 0 else c (k - 1) := rfl

variable {H : Type*} [NormedAddCommGroup H] {n : ℕ}

/-- Single-step `DecSPS-NS` stepsize value given current scaling `c_k`, previous product
`c_{k-1} * γ_{k-1}`, lower scale `γ_l`, initial scale `c₀`, mini-batch `S`, and point `x`. -/
noncomputable def decSPSNSStepVal (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) (c_k prev_prod γ_l c₀ : ℝ)
    (S : Finset (Fin n)) (x : H) : ℝ :=
  min (max (c₀ * γ_l) ((batchObj f S x - lStar S) / ‖gBatch S x‖ ^ 2)) prev_prod / c_k
/-- Defining formula for `Papers.arxiv_2205_04583.decSPSNSStepVal`. -/
theorem decSPSNSStepVal_def (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) (c_k prev_prod γ_l c₀ : ℝ) (S : Finset (Fin n)) (x : H) :
    decSPSNSStepVal f gBatch lStar c_k prev_prod γ_l c₀ S x =
      min (max (c₀ * γ_l) ((batchObj f S x - lStar S) / ‖gBatch S x‖ ^ 2)) prev_prod / c_k := rfl
/-- When `gBatch S x = 0` and `0 ≤ c₀ * γ_l`, `decSPSNSStepVal` clamps the ratio to `c₀ * γ_l`. -/
@[simp, grind =]
theorem decSPSNSStepVal_zero_grad (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) (c_k prev_prod γ_l c₀ : ℝ) (S : Finset (Fin n)) {x : H}
    (hg : gBatch S x = 0) (h0 : 0 ≤ c₀ * γ_l) :
    decSPSNSStepVal f gBatch lStar c_k prev_prod γ_l c₀ S x = min (c₀ * γ_l) prev_prod / c_k := by
  simp [decSPSNSStepVal_def, hg, max_eq_left h0]

variable [Module ℝ H]

/-- Joint `(x^k, γ_{k-1})` state recursion for `DecSPS-NS` starting from `(x₀, γ_b)`. -/
noncomputable def decSPSNSState (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_l γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) : ℕ → H × ℝ
  | 0 => (x₀, γ_b)
  | k + 1 =>
    let st := decSPSNSState f gBatch lStar c γ_l γ_b x₀ ω k
    let γ_k := decSPSNSStepVal f gBatch lStar (c k) (decSPNSCPrev c k * st.2) γ_l (c 0)
      (ω k) st.1
    (st.1 - γ_k • gBatch (ω k) st.1, γ_k)
/-- Defining recursion for `Papers.arxiv_2205_04583.decSPSNSState`. -/
theorem decSPSNSState_def (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_l γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    decSPSNSState f gBatch lStar c γ_l γ_b x₀ ω k =
      Nat.rec (x₀, γ_b) (fun j st ↦
        let γ_j := decSPSNSStepVal f gBatch lStar (c j) (decSPNSCPrev c j * st.2) γ_l (c 0)
          (ω j) st.1
        (st.1 - γ_j • gBatch (ω j) st.1, γ_j)) k := by
  induction k with | zero => rfl | succ k ih => dsimp [decSPSNSState]; rw [ih]
/-- Iterate sequence `x^k` generated by stochastic subgradient descent with `DecSPS-NS`. -/
noncomputable def decSPSNSIter (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_l γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) : H :=
  (decSPSNSState f gBatch lStar c γ_l γ_b x₀ ω k).1
/-- Adaptive stepsize `γ_k` generated by `DecSPS-NS` at iteration `k`. -/
noncomputable def decSPSNSStepsize (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_l γ_b : ℝ) (x₀ : H)
    (ω : ℕ → Finset (Fin n)) (k : ℕ) : ℝ :=
  decSPSNSStepVal f gBatch lStar (c k)
    (decSPNSCPrev c k * (decSPSNSState f gBatch lStar c γ_l γ_b x₀ ω k).2)
    γ_l (c 0) (ω k) (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k)

section DecSPSNSStateSimp
variable (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H) (lStar : Finset (Fin n) → ℝ)
  (c : ℕ → ℝ) (γ_l γ_b : ℝ) (x₀ : H) (ω : ℕ → Finset (Fin n))

/-- Defining formula for `Papers.arxiv_2205_04583.decSPSNSIter`. -/
theorem decSPSNSIter_def (k : ℕ) :
    decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k =
      (decSPSNSState f gBatch lStar c γ_l γ_b x₀ ω k).1 := rfl
/-- Defining formula for `Papers.arxiv_2205_04583.decSPSNSStepsize`. -/
theorem decSPSNSStepsize_def (k : ℕ) :
    decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k =
      decSPSNSStepVal f gBatch lStar (c k)
        (decSPNSCPrev c k * (decSPSNSState f gBatch lStar c γ_l γ_b x₀ ω k).2)
        γ_l (c 0) (ω k) (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k) := rfl
/-- Initial state of `decSPSNSState`. -/
@[simp, grind =]
theorem decSPSNSState_zero : decSPSNSState f gBatch lStar c γ_l γ_b x₀ ω 0 = (x₀, γ_b) := rfl
/-- Recursive step of `decSPSNSState`. -/
@[simp, grind =]
theorem decSPSNSState_succ (k : ℕ) :
    decSPSNSState f gBatch lStar c γ_l γ_b x₀ ω (k + 1) =
      (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k -
          decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k •
            gBatch (ω k) (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k),
        decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k) := rfl
/-- Initial iterate of `decSPSNSIter`. -/
@[simp, grind =]
theorem decSPSNSIter_zero : decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω 0 = x₀ := rfl
/-- Recursive step of `decSPSNSIter`. -/
@[simp, grind =]
theorem decSPSNSIter_succ (k : ℕ) :
    decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω (k + 1) =
      decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k -
        decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k •
          gBatch (ω k) (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k) := rfl
/-- Second component of `decSPSNSState` at `k + 1` equals `decSPSNSStepsize` at `k`. -/
theorem decSPSNSState_snd_succ (k : ℕ) :
    (decSPSNSState f gBatch lStar c γ_l γ_b x₀ ω (k + 1)).2 =
      decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k := rfl
/-- Initial stepsize of `decSPSNSStepsize`. -/
@[simp, grind =]
theorem decSPSNSStepsize_zero :
    decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω 0 =
      decSPSNSStepVal f gBatch lStar (c 0) (c 0 * γ_b) γ_l (c 0) (ω 0) x₀ := rfl
/-- Recursive step of `decSPSNSStepsize`. -/
@[simp, grind =]
theorem decSPSNSStepsize_succ (k : ℕ) :
    decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω (k + 1) =
      decSPSNSStepVal f gBatch lStar (c (k + 1))
        (c k * decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k)
        γ_l (c 0) (ω (k + 1)) (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω (k + 1)) := rfl

end DecSPSNSStateSimp

/-- The `k`-th `DecSPS-NS` state depends only on mini-batches strictly before time `k`. -/
theorem dependsOnlyBefore_decSPSNSState (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_l γ_b : ℝ) (x₀ : H) (k : ℕ) :
    dependsOnlyBefore k (fun ω ↦ decSPSNSState f gBatch lStar c γ_l γ_b x₀ ω k) := by
  induction k with
  | zero => exact dependsOnlyBefore_const (x₀, γ_b)
  | succ k ih =>
    let step : H × ℝ → Finset (Fin n) → H × ℝ := fun st S ↦
      let γ_k := decSPSNSStepVal f gBatch lStar (c k) (decSPNSCPrev c k * st.2) γ_l (c 0) S st.1
      (st.1 - γ_k • gBatch S st.1, γ_k)
    change dependsOnlyBefore (k + 1)
      (fun ω ↦ step (decSPSNSState f gBatch lStar c γ_l γ_b x₀ ω k) (ω k))
    exact dependsOnlyBefore_step ih step

/-- The `k`-th `DecSPS-NS` iterate depends only on mini-batches strictly before time `k`. -/
theorem dependsOnlyBefore_decSPSNSIter (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_l γ_b : ℝ) (x₀ : H) (k : ℕ) :
    dependsOnlyBefore k (fun ω ↦ decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k) :=
  (dependsOnlyBefore_decSPSNSState f gBatch lStar c γ_l γ_b x₀ k).comp Prod.fst

/-- The `k`-th `DecSPS-NS` stepsize depends only on mini-batches at times `0, ..., k`. -/
theorem dependsOnlyBefore_decSPSNSStepsize (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) (c : ℕ → ℝ) (γ_l γ_b : ℝ) (x₀ : H) (k : ℕ) :
    dependsOnlyBefore (k + 1) (fun ω ↦ decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k) :=
  (dependsOnlyBefore_decSPSNSState f gBatch lStar c γ_l γ_b x₀ (k + 1)).comp Prod.snd

/-- If `g i x` is a subgradient of `f i` at `x` for every `i ∈ S`, then `batchGrad g S x` is a
subgradient of `batchObj f S` at `x`. -/
theorem batchGrad_mem_subdifferential_batchObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (f : Fin m → E → ℝ) (g : Fin m → E → E)
    (S : Finset (Fin m)) (x : E)
    (hg : ∀ i ∈ S, g i x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f i y : EReal)) x) :
    batchGrad g S x ∈
      TauCeti.subdifferential (innerₗ E) (fun y ↦ (batchObj f S y : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro x'
  rw [batchObj_def, batchObj_def, batchGrad_def, innerₗ_apply_apply, real_inner_smul_right,
    inner_sum, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
    (inv_nonneg.2 (Nat.cast_nonneg _))
  have hi' := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) (f i)).1 (hg i hi) x'
  rwa [innerₗ_apply_apply] at hi'

end DecSPSNSDefs

/-! ### DecSPS-NS stepsize sandwich bounds and monotonicity -/

section DecSPSNSBounds

private lemma decSPSNSStepVal_bounds {H : Type*} [NormedAddCommGroup H] {n : ℕ}
    (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H) (lStar : Finset (Fin n) → ℝ)
    {c_k prev_prod γ_l c₀ γ_b : ℝ} (hc_k : 0 < c_k)
    (hprev_low : c₀ * γ_l ≤ prev_prod) (hprev_upp : prev_prod ≤ c₀ * γ_b)
    (S : Finset (Fin n)) (x : H) :
    c₀ * γ_l / c_k ≤ decSPSNSStepVal f gBatch lStar c_k prev_prod γ_l c₀ S x ∧
      decSPSNSStepVal f gBatch lStar c_k prev_prod γ_l c₀ S x ≤ c₀ * γ_b / c_k :=
  ⟨div_le_div_of_nonneg_right (le_min (le_max_left _ _) hprev_low) hc_k.le,
    div_le_div_of_nonneg_right ((min_le_right _ _).trans hprev_upp) hc_k.le⟩

/-- Uniform sandwich bounds `c_0 * γ_l / c_k ≤ γ_k ≤ c_0 * γ_b / c_k` for `DecSPS-NS` stepsizes
whenever `0 < c_j` for all `j` and `γ_l ≤ γ_b`. -/
theorem decSPSNSStepsize_bounds {H : Type*} [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k)
    {γ_l γ_b : ℝ} (hγlb : γ_l ≤ γ_b) (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    c 0 * γ_l / c k ≤ decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k ∧
      decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k ≤ c 0 * γ_b / c k := by
  induction k with
  | zero =>
    rw [decSPSNSStepsize_zero]
    exact decSPSNSStepVal_bounds f gBatch lStar (hc_pos 0)
      (mul_le_mul_of_nonneg_left hγlb (hc_pos 0).le) le_rfl (ω 0) x₀
  | succ k ih =>
    rw [decSPSNSStepsize_succ]
    exact decSPSNSStepVal_bounds f gBatch lStar (hc_pos (k + 1))
      ((div_le_iff₀' (hc_pos k)).1 ih.1) ((le_div_iff₀' (hc_pos k)).1 ih.2)
      (ω (k + 1)) (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω (k + 1))

/-- Monotonicity (non-increasing property) `γ_{k+1} ≤ γ_k` of `DecSPS-NS` stepsizes whenever `c`
is positive and non-decreasing and `0 ≤ γ_l ≤ γ_b`. -/
theorem decSPSNSStepsize_antitone {H : Type*} [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k)
    (hc_mono : Monotone c) {γ_l γ_b : ℝ} (hγl : 0 ≤ γ_l) (hγlb : γ_l ≤ γ_b)
    (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω (k + 1) ≤
      decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k := by
  have h1 : decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω (k + 1) ≤
      c k * decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k / c (k + 1) :=
    div_le_div_of_nonneg_right (min_le_right _ _) (hc_pos (k + 1)).le
  have hγ_nonneg : 0 ≤ decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k :=
    (div_nonneg (mul_nonneg (hc_pos 0).le hγl) (hc_pos k).le).trans
      (decSPSNSStepsize_bounds f gBatch lStar hc_pos hγlb x₀ ω k).1
  refine h1.trans ((div_le_iff₀ (hc_pos (k + 1))).2 ?_)
  rw [mul_comm (decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k)]
  exact mul_le_mul_of_nonneg_right (hc_mono (Nat.le_succ k)) hγ_nonneg

/-- Strict positivity `0 < γ_k` of `DecSPS-NS` stepsizes when `0 < c_j` and `0 < γ_l ≤ γ_b`. -/
theorem decSPSNSStepsize_pos {H : Type*} [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (f : Fin n → H → ℝ) (gBatch : Finset (Fin n) → H → H)
    (lStar : Finset (Fin n) → ℝ) {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k)
    {γ_l γ_b : ℝ} (hγl : 0 < γ_l) (hγlb : γ_l ≤ γ_b)
    (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ) :
    0 < decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω k := by
  have hc0 : 0 < c 0 := hc_pos 0; have hck : 0 < c k := hc_pos k
  exact (by positivity : 0 < c 0 * γ_l / c k).trans_le
    (decSPSNSStepsize_bounds f gBatch lStar hc_pos hγlb x₀ ω k).1

end DecSPSNSBounds

/-! ### Non-smooth DecSPS-NS convergence rates -/

section DecSPSNSConvergence

private lemma sum_div_sub_div_le_ns {e γ : ℕ → ℝ} (m : ℕ) (he : ∀ k ≤ m + 1, 0 ≤ e k)
    (hγ_pos : ∀ k ≤ m, 0 < γ k) (hγ_anti : ∀ k < m, γ (k + 1) ≤ γ k) :
    ∑ k ∈ Finset.range (m + 1), (e k / γ k - e (k + 1) / γ k) ≤
      ((Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero m)) e) / γ m := by
  have hind : ∀ j ≤ m,
      ∑ k ∈ Finset.range (j + 1), (e k / γ k - e (k + 1) / γ k) ≤
        (((Finset.range (j + 1)).sup'
          (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero j)) e) - e (j + 1)) / γ j := by
    intro j hj; induction j with
    | zero => simp [sub_div]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      set M1 := (Finset.range (j + 1)).sup' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero j)) e
      set M2 := (Finset.range (j + 2)).sup'
        (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero (j + 1))) e
      have hM12 : M1 ≤ M2 := Finset.sup'_le _ _ fun k hk ↦
        Finset.le_sup' e (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hk)))
      have he_le_M2 : e (j + 1) ≤ M2 :=
        Finset.le_sup' e (Finset.mem_range.2 (Nat.lt_succ_self (j + 1)))
      have h1 : (M1 - e (j + 1)) / γ j ≤ (M2 - e (j + 1)) / γ j :=
        div_le_div_of_nonneg_right (sub_le_sub_right hM12 _) (hγ_pos j (Nat.le_of_succ_le hj)).le
      have h2 : (M2 - e (j + 1)) / γ j ≤ (M2 - e (j + 1)) / γ (j + 1) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (hγ_pos (j + 1) hj) (hγ_anti j hj))
          (sub_nonneg.2 he_le_M2)
      exact (add_le_add ((ih (Nat.le_of_succ_le hj)).trans (h1.trans h2)) le_rfl).trans_eq
        (by ring)
  exact (hind m le_rfl).trans
    (div_le_div_of_nonneg_right (sub_le_self _ (he (m + 1) le_rfl)) (hγ_pos m le_rfl).le)

private lemma ae_mem_batchFinset_at_ns {n B : ℕ} (hBn : B ≤ n) (j : ℕ) :
    ∀ᵐ ω ∂(iidBatchMeasure n B), ω j ∈ batchFinset n B := by
  have := isProbabilityMeasure_iidBatchMeasure hBn
  let g : (ℕ → Finset (Fin n)) → ℝ := fun ω ↦ if ω j ∈ batchFinset n B then 0 else 1
  have hg_dep : dependsOnlyBefore (j + 1) g := fun ω₁ ω₂ hω ↦ by
    dsimp only [g]; rw [hω j (Nat.lt_succ_self j)]
  have hg_eq_zero : ∫ ω, g ω ∂(iidBatchMeasure n B) = 0 := by
    have hstep := integral_iidBatchMeasure_step (k := j) hBn
      ((dependsOnlyBefore_const ()).mono (Nat.zero_le j))
      (fun (_ : Unit) S ↦ if S ∈ batchFinset n B then (0 : ℝ) else 1)
    have hterm : ∑ S ∈ batchFinset n B,
        (if S ∈ batchFinset n B then (0 : ℝ) else (1 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun S hS ↦ ite_eq_left hS
    change ∫ ω, g ω ∂(iidBatchMeasure n B) = 0; rw [hstep, hterm, mul_zero, integral_zero]
  have hg_ae : g =ᵐ[iidBatchMeasure n B] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun ω ↦ by dsimp only [g]; split_ifs <;> norm_num)
      (integrable_of_dependsOnlyBefore hBn hg_dep)).1 hg_eq_zero
  filter_upwards [hg_ae] with ω hω
  dsimp only [g, Pi.zero_apply] at hω; by_contra hnot; rw [ite_eq_right hnot] at hω
  exact one_ne_zero hω

private lemma ae_forall_lt_mem_batchFinset_ns {n B : ℕ} (hBn : B ≤ n) (K : ℕ) :
    ∀ᵐ ω ∂(iidBatchMeasure n B), ∀ j < K, ω j ∈ batchFinset n B := by
  filter_upwards [ae_all_iff.2 fun j ↦ ae_mem_batchFinset_at_ns hBn j] with ω hω j _
  exact hω j

private lemma dependsOnlyBefore_cesaroIter_ns {Ω₀ E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : ℕ → (ℕ → Ω₀) → E) (K : ℕ) (hX : ∀ k < K, dependsOnlyBefore k (X k)) :
    dependsOnlyBefore K (fun ω ↦ cesaroIter (fun k ↦ X k ω) K) := fun ω₁ ω₂ hω ↦ by
  simp only [cesaroIter_def]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    hX k (Finset.mem_range.1 hk) ω₁ ω₂ fun j hj ↦ hω j (hj.trans (Finset.mem_range.1 hk))

private lemma decSPSNS_pathwise_convex_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B K : ℕ} (hK : 0 < K)
    {f : Fin n → H → ℝ} {gBatch : Finset (Fin n) → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_mono : Monotone c)
    {γ_l γ_b : ℝ} (hγl : 0 < γ_l) (hγlb : γ_l ≤ γ_b)
    (hgBatch : ∀ S ∈ batchFinset n B, ∀ x,
      gBatch S x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (batchObj f S y : EReal)) x)
    (x₀ xStar : H) (G_sq : ℝ) {ω : ℕ → Finset (Fin n)} (hω : ∀ j < K, ω j ∈ batchFinset n B)
    (hgrad : ∀ k < K, ‖gBatch (ω k) (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k)‖ ^ 2 ≤ G_sq) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (batchObj f (ω k) (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k) - batchObj f (ω k) xStar) ≤
      (1 / 2) * (c (K - 1) *
          ((Finset.range K).sup' (Finset.nonempty_range_iff.2 hK.ne')
            fun k ↦ ‖decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k - xStar‖ ^ 2) /
          (γ_l * c 0 * K) +
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, c 0 * γ_b * G_sq / c k) := by
  have hc0 : 0 < c 0 := hc_pos 0
  let X := decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω
  let γ := decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω
  have hstep : ∀ k < K, 2 * (batchObj f (ω k) (X k) - batchObj f (ω k) xStar) ≤
      ‖X k - xStar‖ ^ 2 / γ k - ‖X (k + 1) - xStar‖ ^ 2 / γ k + c 0 * γ_b * G_sq / c k := by
    intro k hk
    have hγ_pos : 0 < γ k := decSPSNSStepsize_pos f gBatch lStar hc_pos hγl hγlb x₀ ω k
    have hexp : ‖X (k + 1) - xStar‖ ^ 2 = ‖X k - xStar‖ ^ 2 -
        2 * γ k * ⟪gBatch (ω k) (X k), X k - xStar⟫_ℝ + γ k ^ 2 * ‖gBatch (ω k) (X k)‖ ^ 2 :=
      TauCeti.norm_sub_smul_sub_sq (X k) xStar (gBatch (ω k) (X k)) (γ k)
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (batchObj f (ω k))).1
      (hgBatch (ω k) (hω k hk) (X k)) xStar
    rw [innerₗ_apply_apply, show xStar - X k = -(X k - xStar) by abel, inner_neg_left,
      real_inner_comm] at hsub
    have h2γ : 2 * γ k * (batchObj f (ω k) (X k) - batchObj f (ω k) xStar) ≤
        2 * γ k * ⟪gBatch (ω k) (X k), X k - xStar⟫_ℝ :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg zero_le_two hγ_pos.le)
    have hγ_sq : γ k ^ 2 * ‖gBatch (ω k) (X k)‖ ^ 2 ≤ γ k * (c 0 * γ_b * G_sq / c k) := by
      rw [sq, mul_assoc]; gcongr
      exact (mul_le_mul (decSPSNSStepsize_bounds f gBatch lStar hc_pos hγlb x₀ ω k).2 (hgrad k hk)
        (sq_nonneg _) (div_nonneg (mul_nonneg hc0.le (hγl.le.trans hγlb))
          (hc_pos k).le)).trans_eq (by ring)
    have hγ_ne : γ k ≠ 0 := hγ_pos.ne'
    exact (div_le_div_of_nonneg_right (by linarith :
        γ k * (2 * (batchObj f (ω k) (X k) - batchObj f (ω k) xStar)) ≤
          ‖X k - xStar‖ ^ 2 - ‖X (k + 1) - xStar‖ ^ 2 + γ k * (c 0 * γ_b * G_sq / c k))
      hγ_pos.le).trans_eq' (by field_simp) |>.trans_eq (by field_simp)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  have htel := sum_div_sub_div_le_ns (e := fun k ↦ ‖X k - xStar‖ ^ 2) (γ := γ) m
    (fun _ _ ↦ sq_nonneg _) (fun k _ ↦ decSPSNSStepsize_pos f gBatch lStar hc_pos hγl hγlb x₀ ω k)
    (fun k _ ↦ decSPSNSStepsize_antitone f gBatch lStar hc_pos hc_mono hγl.le hγlb x₀ ω k)
  set M := (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.2 hK.ne')
    fun k ↦ ‖X k - xStar‖ ^ 2
  have hsum : 2 * ∑ k ∈ Finset.range (m + 1), (batchObj f (ω k) (X k) - batchObj f (ω k) xStar) ≤
      M / γ m + ∑ k ∈ Finset.range (m + 1), c 0 * γ_b * G_sq / c k := by
    have h1 := Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.1 hk)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1; exact h1.trans (add_le_add htel le_rfl)
  have hγl_ne : γ_l ≠ 0 := hγl.ne'; have hc0_ne : c 0 ≠ 0 := hc0.ne'
  have hcm_ne : c m ≠ 0 := (hc_pos m).ne'
  have hM_div : M / γ m ≤ c m * M / (γ_l * c 0) :=
    (div_eq_mul_inv M _).symm ▸ (mul_le_mul_of_nonneg_left
      ((inv_anti₀ (div_pos (mul_pos hc0 hγl) (hc_pos m))
        (decSPSNSStepsize_bounds f gBatch lStar hc_pos hγlb x₀ ω m).1).trans_eq
        (inv_div (c 0 * γ_l) (c m)))
      ((sq_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖X k - xStar‖ ^ 2)
        (Finset.mem_range.2 hK)))).trans_eq (by ring)
  have hK_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.2 hK
  have hmain := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add hM_div le_rfl))
    (inv_nonneg.2 (mul_nonneg zero_le_two hK_pos.le))
  rw [show (2 * ((m + 1 : ℕ) : ℝ))⁻¹ * (2 * ∑ k ∈ Finset.range (m + 1),
      (batchObj f (ω k) (X k) - batchObj f (ω k) xStar)) = ((m + 1 : ℕ) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (m + 1), (batchObj f (ω k) (X k) - batchObj f (ω k) xStar) by
    field_simp] at hmain
  refine hmain.trans_eq ?_; rw [Nat.succ_sub_one]; ring

/-- Tight bounded-domain convex convergence rate for `DecSPS-NS`, preserving the factor `1 / 2`
from the one-step subgradient expansion. -/
theorem decSPSNS_bounded_domain_convex_rate_tight {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B K : ℕ} (_hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {gBatch : Finset (Fin n) → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_mono : Monotone c)
    {γ_l γ_b : ℝ} (hγl : 0 < γ_l) (hγlb : γ_l ≤ γ_b)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hgBatch : ∀ S ∈ batchFinset n B, ∀ x,
      gBatch S x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (batchObj f S y : EReal)) x)
    (x₀ : H) {xStar : H} (_hmin : IsMinOn (fullObj f) univ xStar) (D_sq G_sq : ℝ)
    (hdom : ∀ ω, (∀ j < K, ω j ∈ batchFinset n B) →
      ∀ k < K, ‖decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k - xStar‖ ^ 2 ≤ D_sq)
    (hgrad : ∀ ω, (∀ j < K, ω j ∈ batchFinset n B) →
      ∀ k < K, ‖gBatch (ω k) (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k)‖ ^ 2 ≤ G_sq) :
    ∫ ω, (fullObj f (cesaroIter (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      (1 / 2) * (c (K - 1) * D_sq / (γ_l * c 0 * K) +
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, c 0 * γ_b * G_sq / c k) := by
  have := isProbabilityMeasure_iidBatchMeasure hBn
  set μ_meas := iidBatchMeasure n B
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  let X : ℕ → (ℕ → Finset (Fin n)) → H := fun k ω ↦ decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k
  let M : (ℕ → Finset (Fin n)) → ℝ := fun ω ↦
    (Finset.range K).sup' (Finset.nonempty_range_iff.2 hK.ne') fun k ↦ ‖X k ω - xStar‖ ^ 2
  have hX_dep : ∀ k, dependsOnlyBefore k (X k) :=
    fun k ↦ dependsOnlyBefore_decSPSNSIter f gBatch lStar c γ_l γ_b x₀ k
  have hM_int : Integrable M μ_meas := integrable_of_dependsOnlyBefore hBn (k := K) fun ω₁ ω₂ hω ↦
    Finset.sup'_congr (Finset.nonempty_range_iff.2 hK.ne') rfl fun k hk ↦ by
      have hk_eq := hX_dep k ω₁ ω₂ fun j hj ↦ hω j (hj.trans (Finset.mem_range.1 hk))
      dsimp only [X] at hk_eq ⊢; rw [hk_eq]
  have hΔ_int : ∀ k, Integrable (fun ω ↦ fullObj f (X k ω) - fullObj f xStar) μ_meas :=
    fun k ↦ integrable_of_dependsOnlyBefore hBn
      ((hX_dep k).comp (fun x ↦ fullObj f x - fullObj f xStar))
  have hces_int : Integrable
      (fun ω ↦ fullObj f (cesaroIter (fun k ↦ X k ω) K) - fullObj f xStar) μ_meas :=
    integrable_of_dependsOnlyBefore (k := K) hBn
      ((dependsOnlyBefore_cesaroIter_ns X K fun k _ ↦ hX_dep k).comp
        (fun x ↦ fullObj f x - fullObj f xStar))
  let lhsTerm : ℕ → (ℕ → Finset (Fin n)) → ℝ := fun k ω ↦
    batchObj f (ω k) (X k ω) - batchObj f (ω k) xStar
  have hlhs_int : ∀ k ∈ Finset.range K, Integrable (lhsTerm k) μ_meas := fun k hk ↦
    integrable_of_dependsOnlyBefore (k := K) hBn fun ω₁ ω₂ hω ↦ by
      dsimp only [lhsTerm]
      rw [hX_dep k ω₁ ω₂ fun j hj ↦ hω j (hj.trans (Finset.mem_range.1 hk)),
        hω k (Finset.mem_range.1 hk)]
  let C_tail : ℝ := (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, c 0 * γ_b * G_sq / c k
  have hint_le : ∫ ω, ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, lhsTerm k ω) ∂μ_meas ≤
      ∫ ω, ((1 / 2) * (c (K - 1) * M ω / (γ_l * c 0 * K) + C_tail)) ∂μ_meas := by
    refine integral_mono_ae ((integrable_finsetSum _ hlhs_int).const_mul (K : ℝ)⁻¹)
      ((((hM_int.const_mul (c (K - 1))).div_const (γ_l * c 0 * K)).add
        (integrable_const C_tail)).const_mul (1 / 2)) ?_
    filter_upwards [ae_forall_lt_mem_batchFinset_ns hBn K] with ω hω
    exact decSPSNS_pathwise_convex_bound hK lStar hc_pos hc_mono hγl hγlb hgBatch x₀ xStar G_sq
      hω (hgrad ω hω)
  have hlhsAvg_eq : ∫ ω, ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, lhsTerm k ω) ∂μ_meas =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas := by
    rw [integral_const_mul, integral_finsetSum _ hlhs_int]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hstep := integral_iidBatchMeasure_step hBn (hX_dep k)
      (fun x S ↦ batchObj f S x - batchObj f S xStar)
    have havg : ∀ x : H,
        (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, (batchObj f S x - batchObj f S xStar) =
          fullObj f x - fullObj f xStar := fun x ↦ by
      rw [Finset.sum_sub_distrib, mul_sub, batchObj_powersetCard_eq f hB1 hBn x,
        batchObj_powersetCard_eq f hB1 hBn xStar]
    change ∫ ω, (batchObj f (ω k) (X k ω) - batchObj f (ω k) xStar) ∂μ_meas = _
    dsimp only [μ_meas]; rw [hstep]; simp_rw [havg]
  have hrhsAvg_eq :
      ∫ ω, ((1 / 2) * (c (K - 1) * M ω / (γ_l * c 0 * K) + C_tail)) ∂μ_meas =
        (1 / 2) * (c (K - 1) * (∫ ω, M ω ∂μ_meas) / (γ_l * c 0 * K) + C_tail) := by
    rw [integral_const_mul,
      integral_add ((hM_int.const_mul (c (K - 1))).div_const (γ_l * c 0 * K))
        (integrable_const C_tail),
      integral_div, integral_const_mul, integral_const, smul_eq_mul, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_mul]
  have hjensen_int :
      ∫ ω, (fullObj f (cesaroIter (fun k ↦ X k ω) K) - fullObj f xStar) ∂μ_meas ≤
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          ∫ ω, (fullObj f (X k ω) - fullObj f xStar) ∂μ_meas := by
    refine (integral_mono hces_int
      ((integrable_finsetSum (Finset.range K) fun k _ ↦ hΔ_int k).const_mul (K : ℝ)⁻¹)
      fun ω ↦ ?_).trans_eq (by
        rw [integral_const_mul, integral_finsetSum (Finset.range K) fun k _ ↦ hΔ_int k])
    have hj := (convexOn_univ_fullObj f hf).map_sum_le (p := fun k ↦ X k ω)
      (fun _ _ ↦ inv_nonneg.2 hK_pos.le) (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    rw [← Finset.smul_sum, ← cesaroIter_def] at hj
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hconst : (K : ℝ)⁻¹ * ∑ _k ∈ Finset.range K, fullObj f xStar = fullObj f xStar := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hK_pos.ne', one_mul]
    rw [Finset.sum_sub_distrib, mul_sub, hconst]; linarith
  have hM_exp : ∫ ω, M ω ∂μ_meas ≤ D_sq := by
    have hM_ae : M ≤ᵐ[μ_meas] fun _ ↦ D_sq := by
      filter_upwards [ae_forall_lt_mem_batchFinset_ns hBn K] with ω hω
      exact Finset.sup'_le _ _ fun k hk ↦ hdom ω hω k (Finset.mem_range.1 hk)
    simpa using integral_mono_ae hM_int (integrable_const D_sq) hM_ae
  have hc0_le : 0 ≤ c 0 := (hc_pos 0).le; have hcKm1_le : 0 ≤ c (K - 1) := (hc_pos (K - 1)).le
  have hbound : (1 / 2) * (c (K - 1) * (∫ ω, M ω ∂μ_meas) / (γ_l * c 0 * K) + C_tail) ≤
      (1 / 2) * (c (K - 1) * D_sq / (γ_l * c 0 * K) + C_tail) := by gcongr
  exact hjensen_int.trans (hlhsAvg_eq ▸ (hint_le.trans (hrhsAvg_eq ▸ hbound)))

/-- Bounded-domain convex convergence rate for `DecSPS-NS`:
`E[f(x̄^K) - f(x^*)] ≤ c_{K-1} D^2 / (γ_l c_0 K) + K⁻¹ ∑_{k < K} c_0 γ_b G^2 / c_k`. -/
theorem decSPSNS_bounded_domain_convex_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {gBatch : Finset (Fin n) → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_mono : Monotone c)
    {γ_l γ_b : ℝ} (hγl : 0 < γ_l) (hγlb : γ_l ≤ γ_b)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hgBatch : ∀ S ∈ batchFinset n B, ∀ x,
      gBatch S x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (batchObj f S y : EReal)) x)
    (x₀ : H) {xStar : H} (hmin : IsMinOn (fullObj f) univ xStar) (D_sq G_sq : ℝ)
    (hD : 0 ≤ D_sq) (hG : 0 ≤ G_sq)
    (hdom : ∀ ω, (∀ j < K, ω j ∈ batchFinset n B) →
      ∀ k < K, ‖decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k - xStar‖ ^ 2 ≤ D_sq)
    (hgrad : ∀ ω, (∀ j < K, ω j ∈ batchFinset n B) →
      ∀ k < K, ‖gBatch (ω k) (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω k)‖ ^ 2 ≤ G_sq) :
    ∫ ω, (fullObj f (cesaroIter (decSPSNSIter f gBatch lStar c γ_l γ_b x₀ ω) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      c (K - 1) * D_sq / (γ_l * c 0 * K) +
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, c 0 * γ_b * G_sq / c k := by
  have htight := decSPSNS_bounded_domain_convex_rate_tight hn hB1 hBn hK lStar hc_pos hc_mono
    hγl hγlb hf hgBatch x₀ hmin D_sq G_sq hdom hgrad
  have hγb : 0 < γ_b := hγl.trans_le hγlb
  have hR_nonneg : 0 ≤ c (K - 1) * D_sq / (γ_l * c 0 * K) +
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, c 0 * γ_b * G_sq / c k :=
    add_nonneg
      (div_nonneg (mul_nonneg (hc_pos (K - 1)).le hD)
        (mul_nonneg (mul_nonneg hγl.le (hc_pos 0).le) (Nat.cast_nonneg K)))
      (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg K)) (Finset.sum_nonneg fun k _ ↦
        div_nonneg (mul_nonneg (mul_nonneg (hc_pos 0).le hγb.le) hG) (hc_pos k).le))
  exact htight.trans ((by ring : (1 / 2 : ℝ) * _ = _ / 2).trans_le (half_le_self hR_nonneg))

/-- Componentwise-subgradient specialization of `decSPSNS_bounded_domain_convex_rate` using
`gBatch := batchGrad g`. -/
theorem decSPSNS_bounded_domain_convex_rate_componentwise {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_mono : Monotone c)
    {γ_l γ_b : ℝ} (hγl : 0 < γ_l) (hγlb : γ_l ≤ γ_b)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i x, g i x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x)
    (x₀ : H) {xStar : H} (hmin : IsMinOn (fullObj f) univ xStar) (D_sq G_sq : ℝ)
    (hD : 0 ≤ D_sq) (hG : 0 ≤ G_sq)
    (hdom : ∀ ω, (∀ j < K, ω j ∈ batchFinset n B) →
      ∀ k < K, ‖decSPSNSIter f (batchGrad g) lStar c γ_l γ_b x₀ ω k - xStar‖ ^ 2 ≤ D_sq)
    (hgrad : ∀ ω, (∀ j < K, ω j ∈ batchFinset n B) →
      ∀ k < K, ‖batchGrad g (ω k) (decSPSNSIter f (batchGrad g) lStar c γ_l γ_b x₀ ω k)‖ ^ 2 ≤
        G_sq) :
    ∫ ω, (fullObj f (cesaroIter (decSPSNSIter f (batchGrad g) lStar c γ_l γ_b x₀ ω) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      c (K - 1) * D_sq / (γ_l * c 0 * K) +
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, c 0 * γ_b * G_sq / c k :=
  decSPSNS_bounded_domain_convex_rate hn hB1 hBn hK lStar hc_pos hc_mono hγl hγlb hf
    (fun S _ x ↦ batchGrad_mem_subdifferential_batchObj f g S x fun i _ ↦ hg i x)
    x₀ hmin D_sq G_sq hD hG hdom hgrad

private lemma sum_inv_sqrt_succ_le_ns (K : ℕ) :
    ∑ k ∈ Finset.range K, (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    set s1 : ℝ := Real.sqrt K; set s2 : ℝ := Real.sqrt ((K : ℝ) + 1)
    have hs2_pos : 0 < s2 := Real.sqrt_pos.2 (by positivity)
    have hs1_sq : s1 ^ 2 = K := Real.sq_sqrt (Nat.cast_nonneg K)
    have hs2_sq : s2 ^ 2 = (K : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hprod_le : 2 * s1 * s2 ≤ 2 * (K : ℝ) + 1 :=
      le_of_sq_le_sq (by calc (2 * s1 * s2) ^ 2 = 4 * s1 ^ 2 * s2 ^ 2 := by ring
        _ = 4 * (K : ℝ) * ((K : ℝ) + 1) := by rw [hs1_sq, hs2_sq]
        _ ≤ (2 * (K : ℝ) + 1) ^ 2 := by nlinarith) (by positivity)
    have hstep : s2⁻¹ ≤ 2 * (s2 - s1) := by
      rw [inv_eq_one_div, div_le_iff₀ hs2_pos]; nlinarith [hs2_sq]
    linarith

/-- `O(1 / √K)` convex convergence rate for `DecSPS-NS` with `c_k = c₀ √(k + 1)` (`0 < c₀`)
under bounded iterates and subgradients. -/
theorem decSPSNS_sqrt_convex_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (hK : 0 < K)
    {f : Fin n → H → ℝ} {gBatch : Finset (Fin n) → H → H} (lStar : Finset (Fin n) → ℝ)
    {c₀ γ_l γ_b : ℝ} (hc₀ : 0 < c₀) (hγl : 0 < γ_l) (hγlb : γ_l ≤ γ_b)
    (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hgBatch : ∀ S ∈ batchFinset n B, ∀ x,
      gBatch S x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (batchObj f S y : EReal)) x)
    (x₀ : H) {xStar : H} (hmin : IsMinOn (fullObj f) univ xStar) (D_sq G_sq : ℝ)
    (hD : 0 ≤ D_sq) (hG : 0 ≤ G_sq)
    (hdom : ∀ ω, (∀ j < K, ω j ∈ batchFinset n B) →
      ∀ k < K,
        ‖decSPSNSIter f gBatch lStar (fun k ↦ c₀ * Real.sqrt ((k : ℝ) + 1)) γ_l γ_b x₀ ω k -
            xStar‖ ^ 2 ≤ D_sq)
    (hgrad : ∀ ω, (∀ j < K, ω j ∈ batchFinset n B) →
      ∀ k < K,
        ‖gBatch (ω k)
            (decSPSNSIter f gBatch lStar (fun k ↦ c₀ * Real.sqrt ((k : ℝ) + 1))
              γ_l γ_b x₀ ω k)‖ ^ 2 ≤ G_sq) :
    ∫ ω, (fullObj f (cesaroIter
          (decSPSNSIter f gBatch lStar (fun k ↦ c₀ * Real.sqrt ((k : ℝ) + 1)) γ_l γ_b x₀ ω) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B) ≤
      (D_sq / γ_l + 2 * γ_b * G_sq) / Real.sqrt K := by
  let c : ℕ → ℝ := fun k ↦ c₀ * Real.sqrt ((k : ℝ) + 1)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ mul_pos hc₀ (Real.sqrt_pos.2 (by positivity))
  have hc_mono : Monotone c := fun k₁ k₂ hk ↦
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hk 1))
      hc₀.le
  have hbase := decSPSNS_bounded_domain_convex_rate hn hB1 hBn hK lStar hc_pos hc_mono hγl hγlb
    hf hgBatch x₀ hmin D_sq G_sq hD hG hdom hgrad
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.2 hK_pos
  have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK_pos.le
  have hsK_ne : Real.sqrt K ≠ 0 := hsK_pos.ne'; have hc₀_ne : c₀ ≠ 0 := hc₀.ne'
  have hγl_ne : γ_l ≠ 0 := hγl.ne'; have hc0_eq : c 0 = c₀ := by simp [c]
  have hcKm1_eq : c (K - 1) = c₀ * Real.sqrt K := by
    dsimp only [c]
    rw [show ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) by exact_mod_cast Nat.sub_add_cancel hK]
  have hterm1 : c (K - 1) * D_sq / (γ_l * c 0 * K) = (D_sq / γ_l) / Real.sqrt K := by
    rw [hcKm1_eq, hc0_eq]
    calc (c₀ * Real.sqrt K) * D_sq / (γ_l * c₀ * K)
        = (c₀ * Real.sqrt K) * D_sq / (γ_l * c₀ * (Real.sqrt K * Real.sqrt K)) := by rw [hsq]
      _ = (D_sq / γ_l) / Real.sqrt K := by field_simp
  have hγb : 0 < γ_b := hγl.trans_le hγlb
  have hrew : ∑ k ∈ Finset.range K, c 0 * γ_b * G_sq / c k =
      (γ_b * G_sq) * ∑ k ∈ Finset.range K, (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hc0_eq]; dsimp only [c]; field_simp
  have hterm2 : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, c 0 * γ_b * G_sq / c k ≤
      (2 * γ_b * G_sq) / Real.sqrt K := by
    rw [hrew]
    calc (K : ℝ)⁻¹ * ((γ_b * G_sq) * ∑ k ∈ Finset.range K, (Real.sqrt ((k : ℝ) + 1))⁻¹)
        ≤ (K : ℝ)⁻¹ * ((γ_b * G_sq) * (2 * Real.sqrt K)) := by
          gcongr; exact sum_inv_sqrt_succ_le_ns K
      _ = (Real.sqrt K * Real.sqrt K)⁻¹ * ((γ_b * G_sq) * (2 * Real.sqrt K)) := by rw [hsq]
      _ = (2 * γ_b * G_sq) / Real.sqrt K := by field_simp
  exact hbase.trans ((add_le_add hterm1.le hterm2).trans_eq (add_div _ _ _).symm)

end DecSPSNSConvergence

/-! ### Asi–Duchi (2019) adaptive Polyak stepsize and one-step interpolation bound -/

section AsiDuchiDefs

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}

/-- Asi–Duchi lower-truncated adaptive Polyak stepsize
`min α (f_S(x) / ‖∇f_S(x)‖^2)`, returning `0` when `∇f_S(x) = 0`. -/
noncomputable def asiDuchiStepsize (α : ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (S : Finset (Fin n)) (x : H) : ℝ := by
  classical
  exact if batchGrad g S x = 0 then 0 else min α (batchObj f S x / ‖batchGrad g S x‖ ^ 2)

/-- Defining formula for `Papers.arxiv_2205_04583.asiDuchiStepsize`. -/
theorem asiDuchiStepsize_def (α : ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (S : Finset (Fin n)) (x : H) [Decidable (batchGrad g S x = 0)] :
    asiDuchiStepsize α f g S x =
      if batchGrad g S x = 0 then 0 else min α (batchObj f S x / ‖batchGrad g S x‖ ^ 2) := by
  unfold asiDuchiStepsize; congr
/-- When the mini-batch gradient vanishes, `asiDuchiStepsize` vanishes. -/
@[simp, grind =]
theorem asiDuchiStepsize_zero_grad (α : ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (S : Finset (Fin n)) {x : H} (hg : batchGrad g S x = 0) :
    asiDuchiStepsize α f g S x = 0 := by classical simp [asiDuchiStepsize_def, hg]
/-- Evaluation formula for `asiDuchiStepsize` when `batchGrad g S x ≠ 0`. -/
theorem asiDuchiStepsize_of_ne_zero (α : ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (S : Finset (Fin n)) {x : H} (hg : batchGrad g S x ≠ 0) :
    asiDuchiStepsize α f g S x = min α (batchObj f S x / ‖batchGrad g S x‖ ^ 2) := by
  classical simp [asiDuchiStepsize_def, hg]
/-- Nonnegativity of `asiDuchiStepsize` when `0 ≤ α` and `0 ≤ batchObj f S x`. -/
theorem asiDuchiStepsize_nonneg {α : ℝ} (hα : 0 ≤ α) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (S : Finset (Fin n)) {x : H} (hf : 0 ≤ batchObj f S x) :
    0 ≤ asiDuchiStepsize α f g S x := by
  classical rw [asiDuchiStepsize_def]; split_ifs
  · exact le_rfl
  · exact le_min hα (div_nonneg hf (sq_nonneg _))
/-- Upper bound `asiDuchiStepsize α f g S x ≤ α` when `0 ≤ α`. -/
theorem asiDuchiStepsize_le_cap {α : ℝ} (hα : 0 ≤ α) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (S : Finset (Fin n)) (x : H) : asiDuchiStepsize α f g S x ≤ α := by
  classical rw [asiDuchiStepsize_def]; split_ifs
  · exact hα
  · exact min_le_left _ _
/-- Product identity
`f_S(x) * asiDuchiStepsize α f g S x = min (α * f_S(x)) (f_S(x)^2 / ‖∇f_S(x)‖^2)`
whenever `0 ≤ α` and `0 ≤ f_S(x)`. -/
theorem batchObj_mul_asiDuchiStepsize_eq {α : ℝ} (hα : 0 ≤ α) (f : Fin n → H → ℝ)
    (g : Fin n → H → H) (S : Finset (Fin n)) {x : H} (hf : 0 ≤ batchObj f S x) :
    batchObj f S x * asiDuchiStepsize α f g S x =
      min (α * batchObj f S x) (batchObj f S x ^ 2 / ‖batchGrad g S x‖ ^ 2) := by
  rcases eq_or_ne (batchGrad g S x) 0 with hgx | hgx
  · have h0 : (0 : ℝ) ≤ α * batchObj f S x := mul_nonneg hα hf; simp [hgx, h0]
  · rw [asiDuchiStepsize_of_ne_zero α f g S hgx, mul_min_of_nonneg _ _ hf,
      mul_comm (batchObj f S x) α, ← mul_div_assoc, ← sq]
/-- Single-step update of SGD with `asiDuchiStepsize`. -/
noncomputable def asiDuchiStep (α : ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (S : Finset (Fin n)) (x : H) : H := x - asiDuchiStepsize α f g S x • batchGrad g S x
/-- Defining formula for `Papers.arxiv_2205_04583.asiDuchiStep`. -/
theorem asiDuchiStep_def (α : ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (S : Finset (Fin n)) (x : H) :
    asiDuchiStep α f g S x = x - asiDuchiStepsize α f g S x • batchGrad g S x := rfl
/-- When the mini-batch gradient vanishes, `asiDuchiStep` leaves `x` unchanged. -/
@[simp, grind =]
theorem asiDuchiStep_zero_grad (α : ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (S : Finset (Fin n)) {x : H} (hg : batchGrad g S x = 0) :
    asiDuchiStep α f g S x = x := by simp [asiDuchiStep_def, hg]
/-- Iterate sequence generated by SGD with `asiDuchiStepsize` along mini-batch sequence `ω`. -/
noncomputable def asiDuchiIter (α : ℕ → ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (x₀ : H) (ω : ℕ → Finset (Fin n)) (k : ℕ) : H :=
  Nat.rec x₀ (fun j x ↦ asiDuchiStep (α j) f g (ω j) x) k

section AsiDuchiIterSimp
variable (α : ℕ → ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H) (x₀ : H) (ω : ℕ → Finset (Fin n))

/-- Defining formula for `Papers.arxiv_2205_04583.asiDuchiIter`. -/
theorem asiDuchiIter_def (k : ℕ) :
    asiDuchiIter α f g x₀ ω k = Nat.rec x₀ (fun j x ↦ asiDuchiStep (α j) f g (ω j) x) k := rfl
/-- Initial iterate of `asiDuchiIter`. -/
@[simp, grind =]
theorem asiDuchiIter_zero : asiDuchiIter α f g x₀ ω 0 = x₀ := rfl
/-- Recursive step of `asiDuchiIter`. -/
@[simp, grind =]
theorem asiDuchiIter_succ (k : ℕ) :
    asiDuchiIter α f g x₀ ω (k + 1) = asiDuchiStep (α k) f g (ω k) (asiDuchiIter α f g x₀ ω k) :=
  rfl

end AsiDuchiIterSimp

/-- The `k`-th `asiDuchiIter` iterate depends only on mini-batches strictly before time `k`. -/
theorem dependsOnlyBefore_asiDuchiIter (α : ℕ → ℝ) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (x₀ : H) (k : ℕ) : dependsOnlyBefore k (fun ω ↦ asiDuchiIter α f g x₀ ω k) := by
  let F : ℕ → (ℕ → Finset (Fin n)) → H :=
    Nat.rec (motive := fun _ ↦ (ℕ → Finset (Fin n)) → H) (fun _ ↦ x₀)
      (fun j prev ω ↦ asiDuchiStep (α j) f g (ω j) (prev ω))
  have heq : (fun ω ↦ asiDuchiIter α f g x₀ ω k) = F k := by
    ext ω; induction k with
    | zero => rfl
    | succ j ih => exact congrArg (asiDuchiStep (α j) f g (ω j)) ih
  rw [heq]; exact dependsOnlyBefore_iterate x₀ (fun j x S ↦ asiDuchiStep (α j) f g S x) k

/-- Deterministic one-step interpolation inequality for `asiDuchiStep`:
`‖asiDuchiStep α f g S x - x^*‖^2 ≤ ‖x - x^*‖^2 - min (α * f_S(x)) (f_S(x)^2 / ‖∇f_S(x)‖^2)`. -/
theorem norm_asiDuchiStep_sub_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {α : ℝ} (hα : 0 < α) (f : Fin m → E → ℝ) (g : Fin m → E → E)
    (S : Finset (Fin m)) {x xStar : E}
    (hgS : batchGrad g S x ∈
      TauCeti.subdifferential (innerₗ E) (fun y ↦ (batchObj f S y : EReal)) x)
    (hmin : IsMinOn (batchObj f S) univ xStar) (hzero : batchObj f S xStar = 0) :
    ‖asiDuchiStep α f g S x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 -
        min (α * batchObj f S x) (batchObj f S x ^ 2 / ‖batchGrad g S x‖ ^ 2) := by
  set fS := batchObj f S; set gS := batchGrad g S; set γ := asiDuchiStepsize α f g S x
  have hfS_nonneg : 0 ≤ fS x := hzero ▸ hmin (mem_univ x)
  have hγ_nonneg : 0 ≤ γ := asiDuchiStepsize_nonneg hα.le f g S hfS_nonneg
  have hconv : fS x + ⟪gS x, xStar - x⟫_ℝ ≤ fS xStar := by
    have hmem := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) fS).1 hgS xStar
    rwa [innerₗ_apply_apply, real_inner_comm] at hmem
  have hinner : fS x ≤ ⟪gS x, x - xStar⟫_ℝ := by
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at hconv; linarith
  have hγ_norm : γ * ‖gS x‖ ^ 2 ≤ fS x := by
    rcases eq_or_ne (gS x) 0 with hgx | hgx
    · simp [γ, hgx, hfS_nonneg]
    · rw [show γ = asiDuchiStepsize α f g S x from rfl, asiDuchiStepsize_of_ne_zero α f g S hgx]
      have hgn : 0 < ‖gS x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hgx)
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hgn.le).trans_eq
        (div_mul_cancel₀ _ hgn.ne')
  have hγ_sq : γ ^ 2 * ‖gS x‖ ^ 2 ≤ γ * fS x :=
    (by ring : γ ^ 2 * ‖gS x‖ ^ 2 = γ * (γ * ‖gS x‖ ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left hγ_norm hγ_nonneg)
  have h2γ : 2 * γ * fS x ≤ 2 * γ * ⟪gS x, x - xStar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hinner (mul_nonneg zero_le_two hγ_nonneg)
  have hexp : ‖asiDuchiStep α f g S x - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * γ * ⟪gS x, x - xStar⟫_ℝ + γ ^ 2 * ‖gS x‖ ^ 2 :=
    TauCeti.norm_sub_smul_sub_sq x xStar (gS x) γ
  have hprod : fS x * γ = min (α * fS x) (fS x ^ 2 / ‖gS x‖ ^ 2) :=
    batchObj_mul_asiDuchiStepsize_eq hα.le f g S hfS_nonneg
  linarith

end AsiDuchiDefs

/-! ### Convergence of Asi–Duchi stepsizes under sharp and quadratic growth -/

section AsiDuchiConvergence

private lemma asiDuchi_rpow_tendsto_zero {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {n B : ℕ} (hBn : B ≤ n) (f : Fin n → H → ℝ) (g : Fin n → H → H) (x₀ xStar : H)
    {c₁ c₂ α₀ β : ℝ} (hc₁ : x₀ ≠ xStar → 0 < c₁) (hc₂ : 0 < c₂)
    (hc₂_le : x₀ ≠ xStar → c₂ ≤ 1) (hα₀ : 0 < α₀) (hβ : β ≤ 1)
    (hprod : ∀ K : ℕ,
      ∫ ω, ‖asiDuchiIter (fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)) f g x₀ ω K - xStar‖ ^ 2
          ∂(iidBatchMeasure n B) ≤
        (∏ k ∈ Finset.range K, (1 - min c₂ (c₁ * (α₀ * ((k : ℝ) + 1) ^ (-β))))) *
          ‖x₀ - xStar‖ ^ 2) :
    Tendsto (fun K ↦
        ∫ ω, ‖asiDuchiIter (fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)) f g x₀ ω K - xStar‖ ^ 2
          ∂(iidBatchMeasure n B))
      atTop (𝓝 0) := by
  have := isProbabilityMeasure_iidBatchMeasure hBn
  let u : ℕ → ℝ := fun K ↦
    ∫ ω, ‖asiDuchiIter (fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)) f g x₀ ω K - xStar‖ ^ 2
      ∂(iidBatchMeasure n B)
  have hu_nonneg : ∀ K, 0 ≤ u K := fun K ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_ne x₀ xStar with rfl | hx₀
  · have hu_zero : u = fun _ ↦ 0 :=
      funext fun K ↦ le_antisymm (by simpa using hprod K) (hu_nonneg K)
    change Tendsto u atTop (𝓝 0); rw [hu_zero]; exact tendsto_const_nhds
  · have hc₁' := hc₁ hx₀; have hc₂_le' := hc₂_le hx₀
    let a : ℕ → ℝ := fun k ↦ min c₂ (c₁ * (α₀ * ((k : ℝ) + 1) ^ (-β)))
    have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ le_min hc₂.le (by positivity)
    have ha_le_one : ∀ k, 1 * a k ≤ 1 :=
      fun k ↦ (one_mul (a k)).symm ▸ (min_le_left _ _).trans hc₂_le'
    let c_min : ℝ := min c₂ (c₁ * α₀)
    have hcmin_pos : 0 < c_min := lt_min hc₂ (mul_pos hc₁' hα₀)
    have hle_poly : ∀ k : ℕ, polyStepSize c_min 1 1 k ≤ a k := by
      intro k; rw [polyStepSize_apply, Real.rpow_one]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by simp
      have hrpow : ((k : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1) ^ (-β) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      refine le_min (div_le_of_le_mul₀ (by positivity) hc₂.le
        ((min_le_left _ _).trans (le_mul_of_one_le_right hc₂.le hk1))) ?_
      calc c_min / ((k : ℝ) + 1)
          ≤ (c₁ * α₀) / ((k : ℝ) + 1) :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = c₁ * (α₀ * ((k : ℝ) + 1)⁻¹) := by ring
        _ ≤ c₁ * (α₀ * ((k : ℝ) + 1) ^ (-β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow hα₀.le) hc₁'.le
    have hns : ¬ Summable a := by
      intro hs
      have hpoly_sum := Summable.of_nonneg_of_le (polyStepSize_nonneg hcmin_pos.le zero_lt_one)
        hle_poly hs
      rw [summable_polyStepSize_iff hcmin_pos zero_lt_one] at hpoly_sum; exact lt_irrefl 1 hpoly_sum
    have hprod_zero : Tendsto (fun K ↦ ∏ k ∈ Finset.range K, (1 - a k)) atTop (𝓝 0) := by
      simpa [a, Nat.Ico_zero_eq_range] using
        tendsto_prod_one_sub_mul_zero ha_nonneg hns one_pos (m := 0) (fun k _ ↦ ha_le_one k)
    have hmul_zero : Tendsto
        (fun K ↦ (∏ k ∈ Finset.range K, (1 - a k)) * ‖x₀ - xStar‖ ^ 2) atTop (𝓝 0) := by
      rw [← zero_mul (‖x₀ - xStar‖ ^ 2)]; exact hprod_zero.mul_const (‖x₀ - xStar‖ ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_zero hu_nonneg hprod

private lemma asiDuchi_rpow_geometric_of_nonpos {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {n B : ℕ} (hBn : B ≤ n) (f : Fin n → H → ℝ) (g : Fin n → H → H) (x₀ xStar : H)
    {c₁ c₂ α₀ β : ℝ} (hc₁ : 0 ≤ c₁) (hc₂_le : x₀ ≠ xStar → c₂ ≤ 1) (hα₀ : 0 < α₀) (hβ : β ≤ 0)
    (K : ℕ)
    (hprod : ∫ ω, ‖asiDuchiIter (fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)) f g x₀ ω K - xStar‖ ^ 2
        ∂(iidBatchMeasure n B) ≤
      (∏ k ∈ Finset.range K, (1 - min c₂ (c₁ * (α₀ * ((k : ℝ) + 1) ^ (-β))))) *
        ‖x₀ - xStar‖ ^ 2) :
    ∫ ω, ‖asiDuchiIter (fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)) f g x₀ ω K - xStar‖ ^ 2
        ∂(iidBatchMeasure n B) ≤
      (1 - min c₂ (c₁ * α₀)) ^ K * ‖x₀ - xStar‖ ^ 2 := by
  rcases eq_or_ne x₀ xStar with rfl | hx₀
  · simpa using hprod
  · have := isProbabilityMeasure_iidBatchMeasure hBn
    have hprod_le : (∏ k ∈ Finset.range K, (1 - min c₂ (c₁ * (α₀ * ((k : ℝ) + 1) ^ (-β))))) ≤
        (1 - min c₂ (c₁ * α₀)) ^ K := by
      conv_rhs => rw [← Finset.card_range K, ← Finset.prod_const]
      refine Finset.prod_le_prod₀
        (fun k _ ↦ sub_nonneg.2 ((min_le_left _ _).trans (hc₂_le hx₀)))
        fun k _ ↦ sub_le_sub_left ?_ 1
      have hrpow : 1 ≤ ((k : ℝ) + 1) ^ (-β) := Real.one_le_rpow (by simp) (by linarith)
      exact min_le_min_left c₂ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hα₀.le hrpow) hc₁)
    exact hprod.trans (mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _))

private lemma mem_subdifferential_of_hasFDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (hf : ∀ i, ConvexOn ℝ univ (f i)) (hg : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x)
    (i : Fin n) (x : H) :
    g i x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y; rw [innerₗ_apply_apply, real_inner_comm]
  exact (hf i).add_inner_le_of_hasFDerivAt (hg i x) y

private lemma asiDuchiIter_eq_self_of_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} {α : ℕ → ℝ} (hα : ∀ k, 0 < α k)
    (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (hg : ∀ i x, g i x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x)
    (xStar : H)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    {ω : ℕ → Finset (Fin n)} {K : ℕ} (hω : ∀ j < K, ω j ∈ batchFinset n B) :
    ∀ k ≤ K, asiDuchiIter α f g xStar ω k = xStar := by
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    rw [asiDuchiIter_succ, ih (Nat.le_of_succ_le hk)]
    have hSk := hω k hk
    have hstep := norm_asiDuchiStep_sub_sq_le (hα k) f g (ω k)
      (batchGrad_mem_subdifferential_batchObj f g (ω k) xStar fun i _ ↦ hg i xStar)
      (hinterp (ω k) hSk).1 (hinterp (ω k) hSk).2
    rw [(hinterp (ω k) hSk).2, sub_self, norm_zero] at hstep
    exact sub_eq_zero.1 (by simpa using hstep)

private lemma norm_asiDuchiIter_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} {α : ℕ → ℝ} (hα : ∀ k, 0 < α k)
    (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (hg : ∀ i x, g i x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x)
    (x₀ xStar : H)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    {ω : ℕ → Finset (Fin n)} {k : ℕ} (hω : ∀ j < k, ω j ∈ batchFinset n B) :
    ‖asiDuchiIter α f g x₀ ω k - xStar‖ ≤ ‖x₀ - xStar‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [asiDuchiIter_succ]; set x := asiDuchiIter α f g x₀ ω k
    have hSk : ω k ∈ batchFinset n B := hω k (Nat.lt_succ_self k)
    have hstep := norm_asiDuchiStep_sub_sq_le (hα k) f g (ω k)
      (batchGrad_mem_subdifferential_batchObj f g (ω k) x fun i _ ↦ hg i x)
      (hinterp (ω k) hSk).1 (hinterp (ω k) hSk).2
    have hf_nonneg : 0 ≤ batchObj f (ω k) x :=
      (hinterp (ω k) hSk).2 ▸ (hinterp (ω k) hSk).1 (mem_univ x)
    have hmin_nonneg : 0 ≤
        min (α k * batchObj f (ω k) x) (batchObj f (ω k) x ^ 2 / ‖batchGrad g (ω k) x‖ ^ 2) :=
      le_min (mul_nonneg (hα k).le hf_nonneg) (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have ih' := ih fun j hj ↦ hω j (Nat.lt_succ_of_lt hj)
    exact le_of_sq_le_sq ((hstep.trans (sub_le_self _ hmin_nonneg)).trans
      (sq_le_sq' (by linarith [norm_nonneg (x - xStar)]) ih')) (norm_nonneg _)

private lemma asiDuchi_expected_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hBn : B ≤ n)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k)
    (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (hg : ∀ i x, g i x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x)
    (xStar : H)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    (r : ℕ → ℝ) (x₀ : H) (hr_le : x₀ ≠ xStar → ∀ k, r k ≤ 1)
    (hstep_cond : ∀ (k : ℕ) (x : H), ‖x - xStar‖ ≤ ‖x₀ - xStar‖ →
      (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
        ‖asiDuchiStep (α k) f g S x - xStar‖ ^ 2 ≤ (1 - r k) * ‖x - xStar‖ ^ 2)
    (K : ℕ) :
    ∫ ω, ‖asiDuchiIter α f g x₀ ω K - xStar‖ ^ 2 ∂(iidBatchMeasure n B) ≤
      (∏ k ∈ Finset.range K, (1 - r k)) * ‖x₀ - xStar‖ ^ 2 := by
  have := isProbabilityMeasure_iidBatchMeasure hBn
  set μ_meas := iidBatchMeasure n B
  rcases eq_or_ne x₀ xStar with rfl | hx₀
  · have hae : ∀ᵐ ω ∂μ_meas, ‖asiDuchiIter α f g x₀ ω K - x₀‖ ^ 2 = 0 := by
      filter_upwards [ae_forall_lt_mem_batchFinset_ns hBn K] with ω hω
      rw [asiDuchiIter_eq_self_of_eq hα f g hg x₀ hinterp hω K le_rfl, sub_self, norm_zero,
        sq, mul_zero]
    rw [integral_eq_zero_of_ae hae, sub_self, norm_zero, sq, mul_zero, mul_zero]
  · induction K with
    | zero => simp [asiDuchiIter_zero]
    | succ k ih =>
      have hX_dep := dependsOnlyBefore_asiDuchiIter α f g x₀ k
      have hstep_int := integral_iidBatchMeasure_step hBn hX_dep
        (fun x S ↦ ‖asiDuchiStep (α k) f g S x - xStar‖ ^ 2)
      have hint_lhs : Integrable (fun ω ↦ (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
          ‖asiDuchiStep (α k) f g S (asiDuchiIter α f g x₀ ω k) - xStar‖ ^ 2) μ_meas :=
        integrable_of_dependsOnlyBefore hBn (hX_dep.comp fun x : H ↦ (Nat.choose n B : ℝ)⁻¹ *
          ∑ S ∈ batchFinset n B, ‖asiDuchiStep (α k) f g S x - xStar‖ ^ 2)
      have hint_rhs : Integrable
          (fun ω ↦ (1 - r k) * ‖asiDuchiIter α f g x₀ ω k - xStar‖ ^ 2) μ_meas :=
        integrable_of_dependsOnlyBefore hBn (hX_dep.comp fun x : H ↦ (1 - r k) * ‖x - xStar‖ ^ 2)
      have hmono := integral_mono_ae hint_lhs hint_rhs (by
        filter_upwards [ae_forall_lt_mem_batchFinset_ns hBn k] with ω hω
        exact hstep_cond k (asiDuchiIter α f g x₀ ω k)
          (norm_asiDuchiIter_sub_le hα f g hg x₀ xStar hinterp hω))
      rw [integral_const_mul (1 - r k)] at hmono
      calc ∫ ω, ‖asiDuchiIter α f g x₀ ω (k + 1) - xStar‖ ^ 2 ∂μ_meas
          = ∫ ω, ((Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
              ‖asiDuchiStep (α k) f g S (asiDuchiIter α f g x₀ ω k) - xStar‖ ^ 2) ∂μ_meas :=
            hstep_int
        _ ≤ (1 - r k) * ∫ ω, ‖asiDuchiIter α f g x₀ ω k - xStar‖ ^ 2 ∂μ_meas := hmono
        _ ≤ (1 - r k) * ((∏ j ∈ Finset.range k, (1 - r j)) * ‖x₀ - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (hr_le hx₀ k))
        _ = (∏ j ∈ Finset.range (k + 1), (1 - r j)) * ‖x₀ - xStar‖ ^ 2 := by
            rw [Finset.prod_range_succ]; ring

private lemma asiDuchi_lam_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B : ℕ} (hBn : B ≤ n) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (hg : ∀ i x, g i x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x)
    {x₀ xStar : H} (hx₀ : x₀ ≠ xStar)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    {lam₁ α_test : ℝ} (hα_test : 0 < α_test)
    (hbound : lam₁ * ‖x₀ - xStar‖ ^ 2 ≤
      (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
        min (α_test * batchObj f S x₀) (batchObj f S x₀ ^ 2 / ‖batchGrad g S x₀‖ ^ 2)) :
    lam₁ ≤ 1 := by
  set D₀ : ℝ := ‖x₀ - xStar‖
  have hD₀ : 0 < D₀ := norm_pos_iff.2 (sub_ne_zero.2 hx₀)
  have hterm_le : ∀ S ∈ batchFinset n B,
      min (α_test * batchObj f S x₀) (batchObj f S x₀ ^ 2 / ‖batchGrad g S x₀‖ ^ 2) ≤ D₀ ^ 2 := by
    intro S hS
    have hstep := norm_asiDuchiStep_sub_sq_le hα_test f g S
      (batchGrad_mem_subdifferential_batchObj f g S x₀ fun i _ ↦ hg i x₀)
      (hinterp S hS).1 (hinterp S hS).2
    linarith [sq_nonneg ‖asiDuchiStep α_test f g S x₀ - xStar‖]
  have hch_ne : (Nat.choose n B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hBn).ne'
  have havg_le : (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
      min (α_test * batchObj f S x₀) (batchObj f S x₀ ^ 2 / ‖batchGrad g S x₀‖ ^ 2) ≤ D₀ ^ 2 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le)
      (inv_nonneg.2 (Nat.cast_nonneg (Nat.choose n B)))).trans_eq
      (by rw [Finset.sum_const, card_batchFinset, nsmul_eq_mul, inv_mul_cancel_left₀ hch_ne])
  have hsq_le : lam₁ * D₀ ^ 2 ≤ D₀ ^ 2 := hbound.trans havg_le
  nlinarith [sq_pos_of_pos hD₀]

private lemma sharp_growth_lam_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B : ℕ} (hBn : B ≤ n) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (hg : ∀ i x, g i x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x)
    {x₀ xStar : H} (hx₀ : x₀ ≠ xStar)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hsharp : ∀ (α : ℝ) (x : H), 0 < α →
      min (lam₀ * α) (lam₁ * ‖x - xStar‖) * ‖x - xStar‖ ≤
        (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
          min (α * batchObj f S x) (batchObj f S x ^ 2 / ‖batchGrad g S x‖ ^ 2)) :
    lam₁ ≤ 1 := by
  set D₀ : ℝ := ‖x₀ - xStar‖; set α_test : ℝ := lam₁ * D₀ / lam₀
  have hα_test : 0 < α_test := div_pos (mul_pos hlam₁ (norm_pos_iff.2 (sub_ne_zero.2 hx₀))) hlam₀
  have hsg := hsharp α_test x₀ hα_test
  rw [show lam₀ * α_test = lam₁ * D₀ by dsimp only [α_test]; field_simp, min_self] at hsg
  exact asiDuchi_lam_le_one hBn f g hg hx₀ hinterp hα_test (by linarith)

private lemma quad_growth_lam_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n B : ℕ} (hBn : B ≤ n) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (hf : ∀ i, ConvexOn ℝ univ (f i)) (hg : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x)
    {x₀ xStar : H} (hx₀ : x₀ ≠ xStar)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hquad : ∀ (α : ℝ) (x : H), 0 < α →
      min (α * lam₀) lam₁ * ‖x - xStar‖ ^ 2 ≤
        (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
          (batchObj f S x - 0) * asiDuchiStepsize α f g S x) :
    lam₁ ≤ 1 := by
  set α_test : ℝ := lam₁ / lam₀; have hα_test : 0 < α_test := div_pos hlam₁ hlam₀
  have hqg := hquad α_test x₀ hα_test
  rw [show α_test * lam₀ = lam₁ by dsimp only [α_test]; field_simp, min_self] at hqg
  refine asiDuchi_lam_le_one hBn f g (mem_subdifferential_of_hasFDerivAt f g hf hg)
    hx₀ hinterp hα_test (hqg.trans_eq ?_)
  congr 1; refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [sub_zero, batchObj_mul_asiDuchiStepsize_eq hα_test.le f g S
    ((hinterp S hS).2 ▸ (hinterp S hS).1 (mem_univ x₀))]

/-- Product contraction bound for `asiDuchiIter` under subdifferential sharp growth with shared
minimizers: for `α k = α₀ (k + 1)^{-β}` (`0 < α₀`, `β < 1`),
`E[‖x^K - x^*‖^2] ≤ (∏_{k < K} (1 - min lam₁ (lam₀ α_k / ‖x₀ - x^*‖))) * ‖x₀ - x^*‖^2`. -/
theorem asiDuchi_sharp_growth_product_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (_hn : 0 < n) (_hB1 : 1 ≤ B) (hBn : B ≤ n)
    (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (hg : ∀ i x, g i x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x)
    (xStar : H)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hsharp : ∀ (α : ℝ) (x : H), 0 < α →
      min (lam₀ * α) (lam₁ * ‖x - xStar‖) * ‖x - xStar‖ ≤
        (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
          min (α * batchObj f S x) (batchObj f S x ^ 2 / ‖batchGrad g S x‖ ^ 2))
    {α₀ β : ℝ} (hα₀ : 0 < α₀) (_hβ : β < 1) (x₀ : H) (K : ℕ) :
    ∫ ω, ‖asiDuchiIter (fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)) f g x₀ ω K - xStar‖ ^ 2
        ∂(iidBatchMeasure n B) ≤
      (∏ k ∈ Finset.range K,
          (1 - min lam₁ (lam₀ * (α₀ * ((k : ℝ) + 1) ^ (-β)) / ‖x₀ - xStar‖))) *
        ‖x₀ - xStar‖ ^ 2 := by
  let α : ℕ → ℝ := fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)
  have hα : ∀ k, 0 < α k := fun k ↦ mul_pos hα₀ (Real.rpow_pos_of_pos (by positivity) (-β))
  have hch_ne : (Nat.choose n B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hBn).ne'
  refine asiDuchi_expected_norm_sq_le hBn hα f g hg xStar hinterp
    (fun k ↦ min lam₁ (lam₀ * α k / ‖x₀ - xStar‖)) x₀
    (fun hx₀ k ↦ (min_le_left _ _).trans
      (sharp_growth_lam_le_one hBn f g hg hx₀ hinterp hlam₀ hlam₁ hsharp))
    (fun k x hxD₀ ↦ ?_) K
  have havg1 : (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
        ‖asiDuchiStep (α k) f g S x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
        min (α k * batchObj f S x) (batchObj f S x ^ 2 / ‖batchGrad g S x‖ ^ 2) := by
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS ↦
      norm_asiDuchiStep_sub_sq_le (hα k) f g S
        (batchGrad_mem_subdifferential_batchObj f g S x fun i _ ↦ hg i x)
        (hinterp S hS).1 (hinterp S hS).2)
      (inv_nonneg.2 (Nat.cast_nonneg (Nat.choose n B)))
    rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, card_batchFinset, nsmul_eq_mul,
      inv_mul_cancel_left₀ hch_ne] at hsum; exact hsum
  have hsg := hsharp (α k) x (hα k)
  have hmin_le : min lam₁ (lam₀ * α k / ‖x₀ - xStar‖) * ‖x - xStar‖ ^ 2 ≤
      min (lam₀ * α k) (lam₁ * ‖x - xStar‖) * ‖x - xStar‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (x - xStar)) with hd0 | hd_pos
    · rw [← hd0]; simp
    · have hdiv := div_le_div_of_nonneg_left (mul_nonneg hlam₀.le (hα k).le) hd_pos hxD₀
      calc min lam₁ (lam₀ * α k / ‖x₀ - xStar‖) * ‖x - xStar‖ ^ 2
          = (min lam₁ (lam₀ * α k / ‖x₀ - xStar‖) * ‖x - xStar‖) * ‖x - xStar‖ := by ring
        _ ≤ (min lam₁ (lam₀ * α k / ‖x - xStar‖) * ‖x - xStar‖) * ‖x - xStar‖ := by gcongr
        _ = min (lam₀ * α k) (lam₁ * ‖x - xStar‖) * ‖x - xStar‖ := by
            rw [min_mul_of_nonneg _ _ hd_pos.le, div_mul_cancel₀ _ hd_pos.ne', min_comm]
  linarith

/-- Geometric contraction rate under subdifferential sharp growth with shared minimizers when
`β ≤ 0`: `E[‖x^K - x^*‖^2] ≤ (1 - min lam₁ (lam₀ α₀ / ‖x₀ - x^*‖)) ^ K * ‖x₀ - x^*‖^2`. -/
theorem asiDuchi_sharp_growth_geometric_of_nonpos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (hg : ∀ i x, g i x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x)
    (xStar : H)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hsharp : ∀ (α : ℝ) (x : H), 0 < α →
      min (lam₀ * α) (lam₁ * ‖x - xStar‖) * ‖x - xStar‖ ≤
        (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
          min (α * batchObj f S x) (batchObj f S x ^ 2 / ‖batchGrad g S x‖ ^ 2))
    {α₀ β : ℝ} (hα₀ : 0 < α₀) (hβ : β ≤ 0) (x₀ : H) (K : ℕ) :
    ∫ ω, ‖asiDuchiIter (fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)) f g x₀ ω K - xStar‖ ^ 2
        ∂(iidBatchMeasure n B) ≤
      (1 - min lam₁ (lam₀ * α₀ / ‖x₀ - xStar‖)) ^ K * ‖x₀ - xStar‖ ^ 2 := by
  refine (asiDuchi_rpow_geometric_of_nonpos hBn f g x₀ xStar
    (div_nonneg hlam₀.le (norm_nonneg (x₀ - xStar)))
    (fun hx₀ ↦ sharp_growth_lam_le_one hBn f g hg hx₀ hinterp hlam₀ hlam₁ hsharp)
    hα₀ hβ K ((asiDuchi_sharp_growth_product_bound hn hB1 hBn f g hg xStar hinterp
      hlam₀ hlam₁ hsharp hα₀ (hβ.trans_lt zero_lt_one) x₀ K).trans_eq ?_)).trans_eq
    (by rw [div_mul_eq_mul_div])
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 2; ring

/-- Mean-square convergence `E[‖x^K - x^*‖^2] → 0` for `asiDuchiIter` under subdifferential sharp
growth with shared minimizers for all `β < 1`. -/
theorem asiDuchi_sharp_growth_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (hg : ∀ i x, g i x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f i y : EReal)) x)
    (xStar : H)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hsharp : ∀ (α : ℝ) (x : H), 0 < α →
      min (lam₀ * α) (lam₁ * ‖x - xStar‖) * ‖x - xStar‖ ≤
        (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
          min (α * batchObj f S x) (batchObj f S x ^ 2 / ‖batchGrad g S x‖ ^ 2))
    {α₀ β : ℝ} (hα₀ : 0 < α₀) (hβ : β < 1) (x₀ : H) :
    Tendsto (fun K ↦
        ∫ ω, ‖asiDuchiIter (fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)) f g x₀ ω K - xStar‖ ^ 2
          ∂(iidBatchMeasure n B))
      atTop (𝓝 0) := by
  refine asiDuchi_rpow_tendsto_zero hBn f g x₀ xStar
    (fun hx₀ ↦ div_pos hlam₀ (norm_pos_iff.2 (sub_ne_zero.2 hx₀))) hlam₁
    (fun hx₀ ↦ sharp_growth_lam_le_one hBn f g hg hx₀ hinterp hlam₀ hlam₁ hsharp)
    hα₀ hβ.le fun K ↦ (asiDuchi_sharp_growth_product_bound hn hB1 hBn f g hg xStar
      hinterp hlam₀ hlam₁ hsharp hα₀ hβ x₀ K).trans_eq ?_
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 2; ring

/-- Product contraction bound for `asiDuchiIter` under quadratic growth with shared minimizers:
for `α k = α₀ (k + 1)^{-β}` (`0 < α₀`, `β ≤ 1`),
`E[‖x^K - x^*‖^2] ≤ (∏_{k < K} (1 - min (α_k lam₀) lam₁)) * ‖x₀ - x^*‖^2`. -/
theorem asiDuchi_quad_growth_product_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (_hn : 0 < n) (_hB1 : 1 ≤ B) (hBn : B ≤ n)
    (f : Fin n → H → ℝ) (g : Fin n → H → H) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) (xStar : H)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hquad : ∀ (α : ℝ) (x : H), 0 < α →
      min (α * lam₀) lam₁ * ‖x - xStar‖ ^ 2 ≤
        (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
          (batchObj f S x - 0) * asiDuchiStepsize α f g S x)
    {α₀ β : ℝ} (hα₀ : 0 < α₀) (_hβ : β ≤ 1) (x₀ : H) (K : ℕ) :
    ∫ ω, ‖asiDuchiIter (fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)) f g x₀ ω K - xStar‖ ^ 2
        ∂(iidBatchMeasure n B) ≤
      (∏ k ∈ Finset.range K, (1 - min (α₀ * ((k : ℝ) + 1) ^ (-β) * lam₀) lam₁)) *
        ‖x₀ - xStar‖ ^ 2 := by
  let α : ℕ → ℝ := fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)
  have hα : ∀ k, 0 < α k := fun k ↦ mul_pos hα₀ (Real.rpow_pos_of_pos (by positivity) (-β))
  have hch_ne : (Nat.choose n B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hBn).ne'
  refine asiDuchi_expected_norm_sq_le hBn hα f g (mem_subdifferential_of_hasFDerivAt f g hf hg)
    xStar hinterp (fun k ↦ min (α k * lam₀) lam₁) x₀
    (fun hx₀ k ↦ (min_le_right _ _).trans
      (quad_growth_lam_le_one hBn f g hf hg hx₀ hinterp hlam₀ hlam₁ hquad))
    (fun k x _ ↦ ?_) K
  have havg1 : (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
        ‖asiDuchiStep (α k) f g S x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
        (batchObj f S x - 0) * asiDuchiStepsize (α k) f g S x := by
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS ↦ by
      have hstep := norm_asiDuchiStep_sub_sq_le (hα k) f g S
        (batchGrad_mem_subdifferential_batchObj f g S x fun i _ ↦
          mem_subdifferential_of_hasFDerivAt f g hf hg i x)
        (hinterp S hS).1 (hinterp S hS).2
      rw [← batchObj_mul_asiDuchiStepsize_eq (hα k).le f g S
        ((hinterp S hS).2 ▸ (hinterp S hS).1 (mem_univ x))] at hstep
      exact hstep) (inv_nonneg.2 (Nat.cast_nonneg (Nat.choose n B)))
    rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, card_batchFinset, nsmul_eq_mul,
      inv_mul_cancel_left₀ hch_ne] at hsum; simpa [sub_zero] using hsum
  linarith [hquad (α k) x (hα k)]

/-- Geometric contraction rate under quadratic growth with shared minimizers when `β ≤ 0`:
`E[‖x^K - x^*‖^2] ≤ (1 - min (α₀ lam₀) lam₁) ^ K * ‖x₀ - x^*‖^2`. -/
theorem asiDuchi_quad_growth_geometric_of_nonpos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (f : Fin n → H → ℝ) (g : Fin n → H → H) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) (xStar : H)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hquad : ∀ (α : ℝ) (x : H), 0 < α →
      min (α * lam₀) lam₁ * ‖x - xStar‖ ^ 2 ≤
        (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
          (batchObj f S x - 0) * asiDuchiStepsize α f g S x)
    {α₀ β : ℝ} (hα₀ : 0 < α₀) (hβ : β ≤ 0) (x₀ : H) (K : ℕ) :
    ∫ ω, ‖asiDuchiIter (fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)) f g x₀ ω K - xStar‖ ^ 2
        ∂(iidBatchMeasure n B) ≤
      (1 - min (α₀ * lam₀) lam₁) ^ K * ‖x₀ - xStar‖ ^ 2 := by
  refine (asiDuchi_rpow_geometric_of_nonpos hBn f g x₀ xStar hlam₀.le
    (fun hx₀ ↦ quad_growth_lam_le_one hBn f g hf hg hx₀ hinterp hlam₀ hlam₁ hquad)
    hα₀ hβ K ((asiDuchi_quad_growth_product_bound hn hB1 hBn f g hf hg xStar hinterp
      hlam₀ hlam₁ hquad hα₀ (hβ.trans zero_le_one) x₀ K).trans_eq ?_)).trans_eq ?_
  · congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [min_comm]; congr 2; ring
  · rw [min_comm, mul_comm lam₀ α₀]

/-- Mean-square convergence `E[‖x^K - x^*‖^2] → 0` for `asiDuchiIter` under quadratic growth
with shared minimizers for all `β ≤ 1`. -/
theorem asiDuchi_quad_growth_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (f : Fin n → H → ℝ) (g : Fin n → H → H) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hg : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) (xStar : H)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hquad : ∀ (α : ℝ) (x : H), 0 < α →
      min (α * lam₀) lam₁ * ‖x - xStar‖ ^ 2 ≤
        (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
          (batchObj f S x - 0) * asiDuchiStepsize α f g S x)
    {α₀ β : ℝ} (hα₀ : 0 < α₀) (hβ : β ≤ 1) (x₀ : H) :
    Tendsto (fun K ↦
        ∫ ω, ‖asiDuchiIter (fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)) f g x₀ ω K - xStar‖ ^ 2
          ∂(iidBatchMeasure n B))
      atTop (𝓝 0) := by
  refine asiDuchi_rpow_tendsto_zero hBn f g x₀ xStar (fun _ ↦ hlam₀) hlam₁
    (fun hx₀ ↦ quad_growth_lam_le_one hBn f g hf hg hx₀ hinterp hlam₀ hlam₁ hquad)
    hα₀ hβ fun K ↦ (asiDuchi_quad_growth_product_bound hn hB1 hBn f g hf hg xStar
      hinterp hlam₀ hlam₁ hquad hα₀ hβ x₀ K).trans_eq ?_
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [min_comm]; congr 2; ring

end AsiDuchiConvergence

/-! ### Source discrepancy counterexamples -/

section ErrataCounterexamples

private lemma hasFDerivAt_half_sq (x : ℝ) :
    HasFDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (innerSL ℝ x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h : ℝ ↦ (x + h) ^ 2 / 2 - x ^ 2 / 2 - (innerSL ℝ x) h) = fun h ↦ h ^ 2 / 2 := by
    ext h; simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial]; ring
  rw [hrem, Asymptotics.isLittleO_iff]; intro ε hε; rw [Metric.eventually_nhds_iff]
  refine ⟨2 * ε, by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh; rw [Real.norm_of_nonneg (by positivity)]
  calc h ^ 2 / 2 = ‖h‖ * ‖h‖ / 2 := by rw [sq, Real.norm_eq_abs, abs_mul_abs_self]
    _ ≤ (2 * ε) * ‖h‖ / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)) zero_le_two
    _ = ε * ‖h‖ := by ring

private lemma convexOn_half_sq : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change (a * x + b * y) ^ 2 / 2 ≤ a * (x ^ 2 / 2) + b * (y ^ 2 / 2)
  have hid : (a + b) * (a * (x ^ 2 / 2) + b * (y ^ 2 / 2)) - (a * x + b * y) ^ 2 / 2 =
      a * b * (x - y) ^ 2 / 2 := by ring
  rw [hab, one_mul] at hid
  linarith [show 0 ≤ a * b * (x - y) ^ 2 / 2 by positivity]

private lemma batchFinset_one_one :
    batchFinset 1 1 = ({({0} : Finset (Fin 1))} : Finset (Finset (Fin 1))) := by decide

private lemma half_sq_fin1_min :
    ∀ S ∈ batchFinset 1 1,
      IsMinOn (batchObj (fun (_ : Fin 1) (x : ℝ) ↦ x ^ 2 / 2) S) univ (0 : ℝ) ∧
        batchObj (fun (_ : Fin 1) (x : ℝ) ↦ x ^ 2 / 2) S 0 = 0 := fun S hS ↦ by
  rw [batchFinset_one_one, Finset.mem_singleton] at hS; subst hS
  refine ⟨fun y _ ↦ ?_, by simp [batchObj_singleton]⟩
  rw [Set.mem_ofPred_eq, batchObj_singleton, batchObj_singleton]; norm_num; positivity

/-- Counterexample to the misprinted parameter order `γ_l ≥ γ_b` for non-smooth `DecSPS-NS`:
when `γ_l = 2 > 1 = γ_b` and `c_k = 1`, `decSPSNSStepsize ... 0 = 1 < 2 = c 0 * γ_l / c 0`. -/
theorem exists_counterexample_decSPSNS_gamma_l_ge_gamma_b :
    ∃ (f : Fin 1 → ℝ → ℝ) (gBatch : Finset (Fin 1) → ℝ → ℝ) (lStar : Finset (Fin 1) → ℝ)
      (c : ℕ → ℝ) (γ_l γ_b x₀ : ℝ) (ω : ℕ → Finset (Fin 1)),
      (∀ k, 0 < c k) ∧ Monotone c ∧ 0 < γ_l ∧ 0 < γ_b ∧ γ_b ≤ γ_l ∧
      decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω 0 < c 0 * γ_l / c 0 := by
  refine ⟨fun _ x ↦ x ^ 2 / 2, fun _ x ↦ x, fun _ ↦ 0, fun _ ↦ 1, 2, 1, 0, fun _ ↦ {0},
    fun _ ↦ zero_lt_one, monotone_const, by norm_num, zero_lt_one, by norm_num, ?_⟩
  rw [decSPSNSStepsize_zero, decSPSNSStepVal_def]; simp

/-- Counterexample to the misprinted monotonicity direction `γ_{k-1} ≤ γ_k` for `DecSPS-NS`:
with `f_0(x) = x^2 / 2`, `gBatch _ x = x`, `lStar = 0`, `c_k = √(k + 1)`, `γ_l = 1/2`, `γ_b = 1`,
and `x_0 = 0`, all corrected hypotheses hold, yet `γ_1 = (1 / 2) / √2 < 1 / 2 = γ_0`. -/
theorem exists_counterexample_lemma_easy_bounds_NS_direction :
    ∃ (f : Fin 1 → ℝ → ℝ) (gBatch : Finset (Fin 1) → ℝ → ℝ) (lStar : Finset (Fin 1) → ℝ)
      (c : ℕ → ℝ) (γ_l γ_b x₀ : ℝ) (ω : ℕ → Finset (Fin 1)),
      (∀ k, 0 < c k) ∧ Monotone c ∧ 0 < γ_l ∧ γ_l ≤ γ_b ∧
      decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω 1 <
        decSPSNSStepsize f gBatch lStar c γ_l γ_b x₀ ω 0 := by
  let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2; let gBatch : Finset (Fin 1) → ℝ → ℝ := fun _ x ↦ x
  let lStar : Finset (Fin 1) → ℝ := fun _ ↦ 0; let c : ℕ → ℝ := fun k ↦ Real.sqrt ((k : ℝ) + 1)
  let ω : ℕ → Finset (Fin 1) := fun _ ↦ {0}
  have hγ0 : decSPSNSStepsize f gBatch lStar c (1 / 2) 1 0 ω 0 = 1 / 2 := by
    rw [decSPSNSStepsize_zero, decSPSNSStepVal_def]; simp [f, gBatch, lStar, c, ω]; norm_num
  have hγ1 : decSPSNSStepsize f gBatch lStar c (1 / 2) 1 0 ω 1 = (1 / 2) / Real.sqrt 2 := by
    have hx1 : decSPSNSIter f gBatch lStar c (1 / 2) 1 0 ω 1 = 0 := by
      rw [decSPSNSIter_succ]; simp [gBatch, ω]
    rw [decSPSNSStepsize_succ, hx1, hγ0, decSPSNSStepVal_def]
    simp [f, gBatch, lStar, c, ω]; norm_num
  refine ⟨f, gBatch, lStar, c, 1 / 2, 1, 0, ω, fun k ↦ Real.sqrt_pos.2 (by positivity),
    fun k₁ k₂ hk ↦ Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hk 1),
    by norm_num, by norm_num, ?_⟩
  rw [hγ0, hγ1]
  exact div_lt_self (by norm_num) (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two)

/-- Counterexample refuting the printed quartic numerator `(f_S(x) - f_S^*)^2` inside `min` in
 on `f_0(x) = x^2 / 2`: for every `lam₀, lam₁ > 0`, taking `α = 1` and
`x = √(min lam₀ lam₁)` makes the printed expectation `(min lam₀ lam₁)^2 / 8 < (min lam₀ lam₁)^2`. -/
theorem asiDuchi_printed_quartic_counterexample :
    let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2; let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    (∀ i, ConvexOn ℝ univ (f i)) ∧
      (∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) ∧
      (∀ S ∈ batchFinset 1 1, IsMinOn (batchObj f S) univ (0 : ℝ) ∧ batchObj f S 0 = 0) ∧
      ¬ ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∃ lam₁ : ℝ, 0 < lam₁ ∧
        ∀ (α : ℝ) (x : ℝ), 0 < α →
          min (α * lam₀) lam₁ * ‖x - 0‖ ^ 2 ≤
            (Nat.choose 1 1 : ℝ)⁻¹ * ∑ S ∈ batchFinset 1 1,
              (batchObj f S x - 0) *
                (if batchGrad g S x = 0 then 0
                  else min α ((batchObj f S x - 0) ^ 2 / ‖batchGrad g S x‖ ^ 2)) := by
  intro f g
  refine ⟨fun _ ↦ convexOn_half_sq, fun _ x ↦ hasFDerivAt_half_sq x, half_sq_fin1_min, ?_⟩
  rintro ⟨lam₀, hlam₀, lam₁, hlam₁, hbound⟩
  set m : ℝ := min lam₀ lam₁; have hm_pos : 0 < m := lt_min hlam₀ hlam₁
  set x : ℝ := Real.sqrt m; have hx_sq : x ^ 2 = m := Real.sq_sqrt hm_pos.le
  have hinst := hbound 1 x zero_lt_one
  rw [batchFinset_one_one, Finset.sum_singleton, batchObj_singleton, batchGrad_singleton] at hinst
  dsimp only [f, g] at hinst
  rw [ite_eq_right (Real.sqrt_pos.2 hm_pos).ne',
    show ‖x - 0‖ ^ 2 = m by simp [hx_sq], show ‖x‖ ^ 2 = m by simp [hx_sq],
    show (Nat.choose 1 1 : ℝ)⁻¹ = 1 by norm_num, one_mul, one_mul, hx_sq, sub_zero] at hinst
  have hle : m / 2 * min 1 ((m / 2) ^ 2 / m) ≤ m / 2 * ((m / 2) ^ 2 / m) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hval : m / 2 * ((m / 2) ^ 2 / m) = m ^ 2 / 8 := by
    have hm_ne : m ≠ 0 := hm_pos.ne'; field_simp; norm_num
  linarith [sq_pos_of_pos hm_pos]

private lemma half_sq_rpow_iter_ge (ω : ℕ → Finset (Fin 1)) (hω : ∀ j, ω j ∈ batchFinset 1 1)
    (K : ℕ) :
    (1 / 4 : ℝ) ≤ asiDuchiIter (fun k ↦ (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ))
      (fun _ x ↦ x ^ 2 / 2) (fun _ x ↦ x) (1 : ℝ) ω K := by
  let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2; let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  let α : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ)
  have hω0 : ∀ j, ω j = ({0} : Finset (Fin 1)) :=
    fun j ↦ (batchFinset_one_one ▸ Finset.mem_singleton).1 (hω j)
  have hstep_pos : ∀ (k : ℕ) {x : ℝ}, 0 < x →
      asiDuchiStep (α k) f g ({0} : Finset (Fin 1)) x = (1 - α k) * x := fun k x hx ↦ by
    rw [asiDuchiStep_def, asiDuchiStepsize_of_ne_zero (α k) f g {0} (by simpa [g] using hx.ne'),
      batchObj_singleton, batchGrad_singleton]
    dsimp only [f, g]
    have hαk_le : α k ≤ 1 / 2 := by
      dsimp only [α]; rw [show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg (by positivity)]
      exact mul_le_of_le_one_right (by norm_num)
        (inv_le_one_of_one_le₀ (Real.one_le_rpow (by simp) (by norm_num)))
    rw [show (x ^ 2 / 2) / ‖x‖ ^ 2 = 1 / 2 by rw [Real.norm_eq_abs, sq_abs]; field_simp,
      min_eq_left hαk_le, smul_eq_mul]; ring
  cases K with
  | zero => rw [asiDuchiIter_zero]; norm_num
  | succ m =>
    have hm_ge : ∀ j : ℕ, ((j : ℝ) + 2) / (4 * ((j : ℝ) + 1)) ≤
        asiDuchiIter α f g (1 : ℝ) ω (j + 1) := fun j ↦ by
      induction j with
      | zero =>
        rw [asiDuchiIter_succ, asiDuchiIter_zero, hω0 0, hstep_pos 0 zero_lt_one,
          show α 0 = 1 / 2 by simp [α]]; norm_num
      | succ j ih =>
        rw [asiDuchiIter_succ, hω0 (j + 1), hstep_pos (j + 1) (lt_of_lt_of_le (by positivity) ih)]
        have hαj1 : α (j + 1) = 1 / (2 * ((j : ℝ) + 2) ^ 2) := by
          dsimp only [α]
          rw [show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring,
            show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg (by positivity), Real.rpow_two,
            one_div, one_div, mul_inv, mul_comm]
        have hfac_ge : (((j : ℝ) + 1) * ((j : ℝ) + 3)) / ((j : ℝ) + 2) ^ 2 ≤ 1 - α (j + 1) := by
          rw [hαj1]; have hden : 0 < ((j : ℝ) + 2) ^ 2 := by positivity
          rw [le_sub_iff_add_le, div_add' _ _ _ hden.ne', div_le_one hden]
          have halg : ((j : ℝ) + 1) * ((j : ℝ) + 3) + 1 / (2 * ((j : ℝ) + 2) ^ 2) *
              ((j : ℝ) + 2) ^ 2 = ((j : ℝ) + 2) ^ 2 - 1 / 2 := by field_simp; ring
          linarith
        calc (((j + 1 : ℕ) : ℝ) + 2) / (4 * (((j + 1 : ℕ) : ℝ) + 1))
            = ((((j : ℝ) + 1) * ((j : ℝ) + 3)) / ((j : ℝ) + 2) ^ 2) *
                (((j : ℝ) + 2) / (4 * ((j : ℝ) + 1))) := by push_cast; field_simp; ring
          _ ≤ (1 - α (j + 1)) * asiDuchiIter α f g (1 : ℝ) ω (j + 1) :=
              mul_le_mul hfac_ge ih (by positivity) (le_trans (by positivity) hfac_ge)
    exact (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith :
      (1 / 4 : ℝ) ≤ ((m : ℝ) + 2) / (4 * ((m : ℝ) + 1))).trans (hm_ge m)

/-- Counterexample refuting `β > 1` in : on `f_0(x) = x^2 / 2` with
`α₀ = 1/2`, `β = 2`, and `x₀ = 1`, all repaired hypotheses hold with `lam₀ = 1/2` and
`lam₁ = 1/4`, yet `E[‖x^K - 0‖^2] ≥ 1 / 16` for all `K` and does not converge to `0`. -/
theorem asiDuchi_beta_gt_one_counterexample :
    let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / 2; let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let α : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ)
    (∀ i, ConvexOn ℝ univ (f i)) ∧
      (∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) ∧
      (∀ S ∈ batchFinset 1 1, IsMinOn (batchObj f S) univ (0 : ℝ) ∧ batchObj f S 0 = 0) ∧
      (∀ (α' : ℝ) (x : ℝ), 0 < α' →
        min (α' * (1 / 2)) (1 / 4) * ‖x - 0‖ ^ 2 ≤
          (Nat.choose 1 1 : ℝ)⁻¹ * ∑ S ∈ batchFinset 1 1,
            (batchObj f S x - 0) * asiDuchiStepsize α' f g S x) ∧
      (∀ K : ℕ, 1 / 16 ≤
        ∫ ω, ‖asiDuchiIter α f g (1 : ℝ) ω K - 0‖ ^ 2 ∂(iidBatchMeasure 1 1)) ∧
      ¬ Tendsto (fun K ↦
          ∫ ω, ‖asiDuchiIter α f g (1 : ℝ) ω K - 0‖ ^ 2 ∂(iidBatchMeasure 1 1))
        atTop (𝓝 0) := by
  intro f g α; have hBn : 1 ≤ 1 := le_rfl; have := isProbabilityMeasure_iidBatchMeasure hBn
  have hquad : ∀ (α' : ℝ) (x : ℝ), 0 < α' →
      min (α' * (1 / 2)) (1 / 4) * ‖x - 0‖ ^ 2 ≤
        (Nat.choose 1 1 : ℝ)⁻¹ * ∑ S ∈ batchFinset 1 1,
          (batchObj f S x - 0) * asiDuchiStepsize α' f g S x := fun α' x hα' ↦ by
    rw [batchFinset_one_one, Finset.sum_singleton, show (Nat.choose 1 1 : ℝ)⁻¹ = 1 by norm_num,
      one_mul, sub_zero]
    rcases eq_or_ne x 0 with rfl | hx
    · simp [f, g]
    · rw [batchObj_singleton, asiDuchiStepsize_of_ne_zero α' f g {0} (by simpa [g] using hx),
        batchObj_singleton, batchGrad_singleton]
      dsimp only [f, g]
      rw [show (x ^ 2 / 2) / ‖x‖ ^ 2 = 1 / 2 by rw [Real.norm_eq_abs, sq_abs]; field_simp,
        sub_zero, mul_min_of_nonneg _ _ (by positivity : 0 ≤ x ^ 2 / 2)]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [show (x ^ 2 / 2) * α' = (α' * (1 / 2)) * x ^ 2 by ring,
        show (x ^ 2 / 2) * (1 / 2 : ℝ) = (1 / 4 : ℝ) * x ^ 2 by ring,
        ← min_mul_of_nonneg _ _ (sq_nonneg x)]
  have hint_ge : ∀ K : ℕ, 1 / 16 ≤
      ∫ ω, ‖asiDuchiIter α f g (1 : ℝ) ω K - 0‖ ^ 2 ∂(iidBatchMeasure 1 1) := fun K ↦ by
    have hint := integrable_of_dependsOnlyBefore hBn
      ((dependsOnlyBefore_asiDuchiIter α f g (1 : ℝ) K).comp (fun x : ℝ ↦ ‖x - 0‖ ^ 2))
    refine (by simp : (1 / 16 : ℝ) = ∫ _ : ℕ → Finset (Fin 1), (1 / 16 : ℝ)
      ∂(iidBatchMeasure 1 1)).trans_le (integral_mono_ae (integrable_const _) hint ?_)
    filter_upwards [ae_all_iff.2 fun j ↦ ae_mem_batchFinset_at_ns hBn j] with ω hω
    have hge := half_sq_rpow_iter_ge ω hω K
    rw [sub_zero, Real.norm_of_nonneg (by linarith)]; nlinarith
  refine ⟨fun _ ↦ convexOn_half_sq, fun _ x ↦ hasFDerivAt_half_sq x, half_sq_fin1_min, hquad,
    hint_ge, fun htend ↦ ?_⟩
  linarith [show (1 / 16 : ℝ) ≤ 0 from ge_of_tendsto htend (Eventually.of_forall hint_ge)]

end ErrataCounterexamples

end Papers.arxiv_2205_04583

end
