module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Permenter, "Log-domain interior-point
   methods for convex quadratic programming", arXiv:2212.02294,
   https://arxiv.org/abs/2212.02294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02294.CentralPath
public import Papers.arxiv_2212_02294.Divergence
public import Papers.arxiv_2212_02294.DivergenceConvergence
public import Papers.arxiv_2212_02294.NewtonStep

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Short-Step Log-Domain Interior-Point Algorithm

This module formalizes Section 3.1 (*Short-step algorithm*) and the short-step algorithm in
Figure 1 (, left) of Frank Permenter, *Log-domain interior-point methods
for convex quadratic programming*, `arXiv:2212.02294` (submitted 2022-12-05):

- `Papers.arxiv_2212_02294.divergence_centeredPoint_le`: central-path divergence bound
  $h(\hat v(\mu_1), \hat v(\mu_2)) \le m \, q(\frac{1}{2}\log(\mu_1/\mu_2))$.
- `Papers.arxiv_2212_02294.shortStepOuterIter`, `Papers.arxiv_2212_02294.shortStepSteps`,
  `Papers.arxiv_2212_02294.shortStepSteps_spec`, `Papers.arxiv_2212_02294.shortStep`:
  the short-step algorithm (, left) and the exact halting-time
  characterization of the outer loop `while μ > μ_f`.
- `Papers.arxiv_2212_02294.shortStep_complexity_and_accuracy`:
  $O(\sqrt{m}\log(\mu_0/\mu_f))$ iteration complexity and terminal accuracy.
- `Papers.arxiv_2212_02294.exists_shortStep_params`: joint satisfiability of the short-step
  parameter selection criteria.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None in these results.
-/

@[expose] public section

namespace Papers.arxiv_2212_02294

open Matrix Set Filter
open scoped BigOperators Topology

section ShortStep

private lemma quadScaling_eq_cosh (t : ℝ) : quadScaling t = 2 * (Real.cosh t - 1) := rfl

private lemma quadScaling_zero : quadScaling 0 = 0 := by
  rw [quadScaling_eq_cosh, Real.cosh_zero]
  ring

private lemma quadScalingInv_zero : quadScalingInv 0 = 0 := by
  calc
    quadScalingInv 0 = quadScalingInv (quadScaling 0) := by rw [quadScaling_zero]
    _ = 0 := quadScalingInv_quadScaling le_rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Lemma 3.1: for all `μ₁, μ₂ > 0`, the centered points `v̂(μ₁)` and
`v̂(μ₂)` satisfy `h(v̂(μ₁), v̂(μ₂)) ≤ m · q((1/2) log(μ₁ / μ₂))`. -/
theorem divergence_centeredPoint_le
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    divergence (centeredPoint hreg μ₁) (centeredPoint hreg μ₂) ≤
      (Fintype.card κ : ℝ) * quadScaling ((1 / 2 : ℝ) * Real.log (μ₁ / μ₂)) := by
  let v₁ := centeredPoint hreg μ₁
  let v₂ := centeredPoint hreg μ₂
  let x₁ := centeredPrimal hreg μ₁
  let x₂ := centeredPrimal hreg μ₂
  let w₁ := vecExp v₁
  let w₂ := vecExp v₂
  let w₁inv := vecExp (-v₁)
  let w₂inv := vecExp (-v₂)
  let k₁ := Real.sqrt μ₁
  let k₂ := Real.sqrt μ₂
  have hk₁_pos : 0 < k₁ := Real.sqrt_pos.mpr hμ₁
  have hk₂_pos : 0 < k₂ := Real.sqrt_pos.mpr hμ₂
  have hcp₁ := isLogCentralPathPoint_centeredPoint hreg hμ₁
  have hcp₂ := isLogCentralPathPoint_centeredPoint hreg hμ₂
  have hw₁_dot_inv : w₁ ⬝ᵥ w₁inv = (Fintype.card κ : ℝ) := by
    simp only [dotProduct, w₁, w₁inv, vecExp_apply, Pi.neg_apply]
    have h1 : ∀ i : κ, Real.exp (v₁ i) * Real.exp (-v₁ i) = 1 := fun i ↦ by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hw₂_dot_inv : w₂ ⬝ᵥ w₂inv = (Fintype.card κ : ℝ) := by
    simp only [dotProduct, w₂, w₂inv, vecExp_apply, Pi.neg_apply]
    have h1 : ∀ i : κ, Real.exp (v₂ i) * Real.exp (-v₂ i) = 1 := fun i ↦ by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hb_eq : k₁ • w₁inv - A *ᵥ x₁ = k₂ • w₂inv - A *ᵥ x₂ := by
    have h1 : k₁ • w₁inv = A *ᵥ x₁ + b := hcp₁.2
    have h2 : k₂ • w₂inv = A *ᵥ x₂ + b := hcp₂.2
    ext i
    have hi1 := congr_fun h1 i
    have hi2 := congr_fun h2 i
    simp only [Pi.sub_apply, Pi.add_apply] at hi1 hi2 ⊢
    linarith
  have hdot₁ : k₂ * (w₁ ⬝ᵥ w₂inv) =
      k₁ * (Fintype.card κ : ℝ) + w₁ ⬝ᵥ (A *ᵥ (x₂ - x₁)) := by
    have h := congr_arg (fun u : κ → ℝ ↦ w₁ ⬝ᵥ u) hb_eq
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hw₁_dot_inv] at h
    have hsub : w₁ ⬝ᵥ (A *ᵥ (x₂ - x₁)) = w₁ ⬝ᵥ (A *ᵥ x₂) - w₁ ⬝ᵥ (A *ᵥ x₁) := by
      rw [Matrix.mulVec_sub, dotProduct_sub]
    linarith
  have hdot₂ : k₁ * (w₂ ⬝ᵥ w₁inv) =
      k₂ * (Fintype.card κ : ℝ) + w₂ ⬝ᵥ (A *ᵥ (x₁ - x₂)) := by
    have h := congr_arg (fun u : κ → ℝ ↦ w₂ ⬝ᵥ u) hb_eq
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hw₂_dot_inv] at h
    have hsub : w₂ ⬝ᵥ (A *ᵥ (x₁ - x₂)) = w₂ ⬝ᵥ (A *ᵥ x₁) - w₂ ⬝ᵥ (A *ᵥ x₂) := by
      rw [Matrix.mulVec_sub, dotProduct_sub]
    linarith
  have hW_diff : Aᵀ *ᵥ (k₁ • w₁ - k₂ • w₂) = W *ᵥ (x₁ - x₂) := by
    have h1 : k₁ • (Aᵀ *ᵥ w₁) = W *ᵥ x₁ + c := hcp₁.1
    have h2 : k₂ • (Aᵀ *ᵥ w₂) = W *ᵥ x₂ + c := hcp₂.1
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sub]
    ext j
    have hj1 := congr_fun h1 j
    have hj2 := congr_fun h2 j
    simp only [Pi.sub_apply, Pi.add_apply] at hj1 hj2 ⊢
    linarith
  have hquad_nonpos : (k₁ • w₁ - k₂ • w₂) ⬝ᵥ (A *ᵥ (x₂ - x₁)) ≤ 0 := by
    have hid : (k₁ • w₁ - k₂ • w₂) ⬝ᵥ (A *ᵥ (x₂ - x₁)) =
        -((x₁ - x₂) ⬝ᵥ (W *ᵥ (x₁ - x₂))) := by
      calc
        (k₁ • w₁ - k₂ • w₂) ⬝ᵥ (A *ᵥ (x₂ - x₁)) =
            ((k₁ • w₁ - k₂ • w₂) ᵥ* A) ⬝ᵥ (x₂ - x₁) := Matrix.dotProduct_mulVec _ _ _
        _ = (Aᵀ *ᵥ (k₁ • w₁ - k₂ • w₂)) ⬝ᵥ (x₂ - x₁) := by rw [Matrix.mulVec_transpose]
        _ = (W *ᵥ (x₁ - x₂)) ⬝ᵥ (x₂ - x₁) := by rw [hW_diff]
        _ = (x₂ - x₁) ⬝ᵥ (W *ᵥ (x₁ - x₂)) := dotProduct_comm _ _
        _ = -((x₁ - x₂) ⬝ᵥ (W *ᵥ (x₁ - x₂))) := by rw [← neg_sub x₁ x₂, neg_dotProduct]
    rw [hid]
    have hnn : 0 ≤ (x₁ - x₂) ⬝ᵥ (W *ᵥ (x₁ - x₂)) := by
      simpa using hreg.posSemidef_W.dotProduct_mulVec_nonneg (x₁ - x₂)
    exact neg_nonpos.mpr hnn
  have hsum_scaled : k₁ * k₂ * (w₁ ⬝ᵥ w₂inv + w₂ ⬝ᵥ w₁inv) ≤
      (k₁ ^ 2 + k₂ ^ 2) * (Fintype.card κ : ℝ) := by
    have hlin : (k₁ • w₁ - k₂ • w₂) ⬝ᵥ (A *ᵥ (x₂ - x₁)) =
        k₁ * (w₁ ⬝ᵥ (A *ᵥ (x₂ - x₁))) + k₂ * (w₂ ⬝ᵥ (A *ᵥ (x₁ - x₂))) := by
      rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, ← neg_sub x₂ x₁,
        Matrix.mulVec_neg, dotProduct_neg]
      simp only [smul_eq_mul]
      ring
    nlinarith
  have hk₁k₂_pos : 0 < k₁ * k₂ := mul_pos hk₁_pos hk₂_pos
  have hdiv_le : w₁ ⬝ᵥ w₂inv + w₂ ⬝ᵥ w₁inv ≤
      (Fintype.card κ : ℝ) * (k₁ / k₂ + k₂ / k₁) := by
    rw [← mul_le_mul_iff_right₀ hk₁k₂_pos]
    have hrhs : k₁ * k₂ * ((Fintype.card κ : ℝ) * (k₁ / k₂ + k₂ / k₁)) =
        (k₁ ^ 2 + k₂ ^ 2) * (Fintype.card κ : ℝ) := by
      field_simp [hk₁_pos.ne', hk₂_pos.ne']
    rw [hrhs]
    linarith
  have hcosh_eq : k₁ / k₂ + k₂ / k₁ =
      2 * Real.cosh ((1 / 2 : ℝ) * Real.log (μ₁ / μ₂)) := by
    have hlog_eq : Real.log (k₁ / k₂) = (1 / 2 : ℝ) * Real.log (μ₁ / μ₂) := by
      have hsqrt_div : k₁ / k₂ = Real.sqrt (μ₁ / μ₂) :=
        (Real.sqrt_div hμ₁.le μ₂).symm
      rw [hsqrt_div, Real.log_sqrt (div_nonneg hμ₁.le hμ₂.le)]
      ring
    rw [← hlog_eq, Real.cosh_eq, Real.exp_neg, Real.exp_log (div_pos hk₁_pos hk₂_pos), inv_div]
    ring
  have hdiv_def : divergence (centeredPoint hreg μ₁) (centeredPoint hreg μ₂) =
      w₁ ⬝ᵥ w₂inv + w₂ ⬝ᵥ w₁inv - 2 * (Fintype.card κ : ℝ) := by
    change w₁ ⬝ᵥ w₂inv + w₁inv ⬝ᵥ w₂ - 2 * (Fintype.card κ : ℝ) = _
    rw [dotProduct_comm w₁inv w₂]
  rw [hdiv_def, quadScaling_eq_cosh]
  rw [hcosh_eq] at hdiv_le
  linarith

private lemma quadScaling_mul_le_sq {r s : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hs : 0 ≤ s) :
    quadScaling (r * s) ≤ r ^ 2 * quadScaling s := by
  rcases eq_or_lt_of_le hr₀ with rfl | hr_pos
  · simp [quadScaling_zero]
  rcases eq_or_lt_of_le hr₁ with rfl | hr_lt_one
  · simp
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [quadScaling_zero]
  by_contra hnot
  push Not at hnot
  let g : ℝ → ℝ := fun t ↦ t ^ 2 * quadScaling s - quadScaling (t * s)
  let g' : ℝ → ℝ := fun t ↦ 2 * t * quadScaling s - 2 * s * Real.sinh (t * s)
  let g'' : ℝ → ℝ := fun t ↦ 2 * quadScaling s - 2 * s ^ 2 * Real.cosh (t * s)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * quadScaling s) (2 * t * quadScaling s) t := by
      have hm : HasDerivAt (fun x : ℝ ↦ x * x) (1 * t + t * 1) t :=
        (hasDerivAt_id t).mul (hasDerivAt_id t)
      have hsq_eq : (fun x : ℝ ↦ x * x) = fun x : ℝ ↦ x ^ 2 := funext fun x ↦ (sq x).symm
      rw [hsq_eq] at hm
      exact (hm.mul_const (quadScaling s)).congr_deriv (by ring)
    have hq : HasDerivAt quadScaling (2 * Real.sinh (t * s)) (t * s) :=
      (((Real.hasDerivAt_cosh (t * s)).sub_const 1).const_mul 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ quadScaling (x * s)) (2 * s * Real.sinh (t * s)) t := by
      have hc : HasDerivAt (quadScaling ∘ fun x : ℝ ↦ x * s) (2 * Real.sinh (t * s) * s) t :=
        hq.comp t (hasDerivAt_mul_const s)
      simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hc
    exact h1.sub h2
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x * quadScaling s) (2 * quadScaling s) t :=
      (((hasDerivAt_id t).const_mul 2).mul_const (quadScaling s)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * s * Real.sinh (x * s))
        (2 * s ^ 2 * Real.cosh (t * s)) t := by
      have hsh : HasDerivAt Real.sinh (Real.cosh (t * s)) (t * s) := Real.hasDerivAt_sinh (t * s)
      exact ((hsh.comp t ((hasDerivAt_id t).mul_const s)).const_mul (2 * s)).congr_deriv (by ring)
    exact h1.sub h2
  have hg0 : g 0 = 0 := by simp [g, quadScaling_zero]
  have hg1 : g 1 = 0 := by simp [g]
  have hgr : g r < 0 := by dsimp [g]; linarith
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope g g' hr_pos
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope g g' hr_lt_one
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  have hc₁_lt_c₂ : c₁ < c₂ := lt_trans hc₁_mem.2 hc₂_mem.1
  have hg'c₁_neg : g' c₁ < 0 := by
    rw [hc₁_eq, hg0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hgr hr_pos
  have hg'c₂_pos : 0 < g' c₂ := by
    rw [hc₂_eq, hg1, zero_sub]
    exact div_pos (by linarith) (sub_pos.mpr hr_lt_one)
  obtain ⟨c₃, hc₃_mem, hc₃_eq⟩ := exists_hasDerivAt_eq_slope g' g'' hc₁_lt_c₂
    (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg'_deriv t)
  have hg''c₃_pos : 0 < g'' c₃ := by
    rw [hc₃_eq]
    exact div_pos (by linarith) (sub_pos.mpr hc₁_lt_c₂)
  obtain ⟨c₄, hc₄_mem, hc₄_eq⟩ := exists_hasDerivAt_eq_slope g' g'' hc₁_mem.1
    (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg'_deriv t)
  have hc₄_lt_c₃ : c₄ < c₃ := lt_trans hc₄_mem.2 hc₃_mem.1
  have hcosh_le : Real.cosh (c₄ * s) ≤ Real.cosh (c₃ * s) := by
    apply Real.cosh_le_cosh.mpr
    have hc₄_nn : 0 ≤ c₄ * s := mul_nonneg hc₄_mem.1.le hs_pos.le
    have hc₃_nn : 0 ≤ c₃ * s := mul_nonneg (lt_trans hc₄_mem.1 hc₄_lt_c₃).le hs_pos.le
    rw [abs_of_nonneg hc₄_nn, abs_of_nonneg hc₃_nn]
    exact mul_le_mul_of_nonneg_right hc₄_lt_c₃.le hs_pos.le
  have hg''c₄_pos : 0 < g'' c₄ := by
    dsimp [g''] at hg''c₃_pos ⊢
    nlinarith [sq_pos_of_pos hs_pos]
  have hg'0 : g' 0 = 0 := by simp [g']
  rw [hc₄_eq, hg'0, sub_zero, sub_zero] at hg''c₄_pos
  have hdiv_neg : g' c₁ / c₁ < 0 := div_neg_of_neg_of_pos hg'c₁_neg hc₁_mem.1
  linarith

section ShortStepAlg

variable [DecidableEq ι] [DecidableEq κ]

/-- Outer iteration loop of `shortstep`: at each outer step, updates
`μ ← μ / k` and applies `N` full Newton steps at the new `μ`. -/
noncomputable def shortStepOuterIter
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (k : ℝ) (N : ℕ) (v₀ : κ → ℝ) (μ₀ : ℝ) : ℕ → (κ → ℝ) × ℝ
  | 0 => (v₀, μ₀)
  | t + 1 =>
    let p := shortStepOuterIter W c A b k N v₀ μ₀ t
    let μ' := p.2 / k
    (fullNewtonIter W c A b μ' p.1 N, μ')

/-- Number of outer μ-reduction cycles `⌈log(μ₀ / μ_f) / log k⌉` for `shortstep`. -/
noncomputable def shortStepSteps (k μ₀ μf : ℝ) : ℕ :=
  Nat.ceil (Real.log (μ₀ / μf) / Real.log k)

/-- The short-step log-domain interior-point algorithm (, left). -/
noncomputable def shortStep
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (k : ℝ) (N : ℕ) (v₀ : κ → ℝ) (μ₀ μf : ℝ) : (κ → ℝ) × ℝ :=
  shortStepOuterIter W c A b k N v₀ μ₀ (shortStepSteps k μ₀ μf)

/-- Exact halting-time characterization for the `while μ > μ_f` outer loop of `shortstep`
(, left): for `1 < k`, `0 < μ₀`, and `0 < μf`, the `t`-th outer iterate
satisfies `μf < μ_t` if and only if `t < shortStepSteps k μ₀ μf`. -/
theorem shortStepSteps_spec
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (N : ℕ) (v₀ : κ → ℝ) {k μ₀ μf : ℝ}
    (hk : 1 < k) (hμ₀ : 0 < μ₀) (hμf : 0 < μf) (t : ℕ) :
    μf < (shortStepOuterIter W c A b k N v₀ μ₀ t).2 ↔ t < shortStepSteps k μ₀ μf := by
  have hk_pos : 0 < k := lt_trans zero_lt_one hk
  have hlogk_pos : 0 < Real.log k := Real.log_pos hk
  have hsnd : ∀ n : ℕ, (shortStepOuterIter W c A b k N v₀ μ₀ n).2 = μ₀ / k ^ n := by
    intro n
    induction n with
    | zero => simp [shortStepOuterIter]
    | succ n ih =>
      simp only [shortStepOuterIter, ih, pow_succ, div_div]
  rw [hsnd t, shortStepSteps]
  have hkt_pos : 0 < k ^ t := pow_pos hk_pos t
  calc
    μf < μ₀ / k ^ t ↔ μf * k ^ t < μ₀ := lt_div_iff₀ hkt_pos
    _ ↔ k ^ t * μf < μ₀ := by rw [mul_comm]
    _ ↔ k ^ t < μ₀ / μf := (lt_div_iff₀ hμf).symm
    _ ↔ Real.log (k ^ t) < Real.log (μ₀ / μf) :=
      (Real.log_lt_log_iff hkt_pos (div_pos hμ₀ hμf)).symm
    _ ↔ (t : ℝ) * Real.log k < Real.log (μ₀ / μf) := by rw [Real.log_pow]
    _ ↔ (t : ℝ) < Real.log (μ₀ / μf) / Real.log k := (lt_div_iff₀ hlogk_pos).symm
    _ ↔ t < Nat.ceil (Real.log (μ₀ / μf) / Real.log k) := Nat.lt_ceil.symm

/-- Theorem 3.1: iteration complexity and terminal accuracy of
`shortstep` initialized at `(v̂(μ₀), μ₀, μ_f)`. -/
theorem shortStep_complexity_and_accuracy
    [Nonempty κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b)
    {θ ε k μ₀ μf : ℝ} {N : ℕ}
    (hθ₀ : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hε₀ : 0 < ε) (hε_lt : ε < quadScalingInv θ)
    (hk_pos : 0 < k) (hμ₀ : 0 < μ₀) (hμf₀ : 0 < μf)
    (hN : θ ^ (2 ^ N) ≤ ε ^ 2)
    (hk : (1 / 2 : ℝ) * Real.log k =
      quadScalingInv ((1 / (Fintype.card κ : ℝ)) * (quadScalingInv θ - ε) ^ 2)) :
    let ζ := quadScalingInv θ - ε
    let c_const := 2 * quadScalingInv (ζ ^ 2)
    let out := shortStep W c A b k N (centeredPoint hreg μ₀) μ₀ μf
    N * shortStepSteps k μ₀ μf ≤
      N * Nat.ceil (c_const⁻¹ * Real.sqrt (Fintype.card κ : ℝ) * Real.log (μ₀ / μf)) ∧
    euclNorm (out.1 - centeredPoint hreg out.2) ≤ ε ∧
    out.2 ≤ μf := by
  intro ζ c_const out
  have hm_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm_ge_one : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hζ_pos : 0 < ζ := sub_pos.mpr hε_lt
  have hζ_sq_pos : 0 < ζ ^ 2 := sq_pos_of_pos hζ_pos
  have hinv_ζ_pos : 0 < quadScalingInv (ζ ^ 2) := by
    have h0 : quadScalingInv 0 = 0 := quadScalingInv_zero
    rw [← h0]
    exact strictMonoOn_quadScalingInv (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hζ_sq_pos.le) hζ_sq_pos
  have hc_pos : 0 < c_const := by dsimp [c_const]; linarith
  have hinv_mζ_pos : 0 < quadScalingInv ((1 / (Fintype.card κ : ℝ)) * ζ ^ 2) := by
    have h0 : quadScalingInv 0 = 0 := quadScalingInv_zero
    rw [← h0]
    exact strictMonoOn_quadScalingInv (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by positivity)) (by positivity)
  have hlogk_pos : 0 < Real.log k := by
    have h1 : (1 / 2 : ℝ) * Real.log k =
        quadScalingInv ((1 / (Fintype.card κ : ℝ)) * ζ ^ 2) := hk
    linarith
  -- Step 1: Complexity bound via q(q⁻¹(ζ²) / √m) ≤ (1/m) ζ²
  have hc_le_logk : c_const / Real.sqrt (Fintype.card κ : ℝ) ≤ Real.log k := by
    let r : ℝ := 1 / Real.sqrt (Fintype.card κ : ℝ)
    let s : ℝ := quadScalingInv (ζ ^ 2)
    have hr_pos : 0 < r := div_pos zero_lt_one (Real.sqrt_pos.mpr hm_pos)
    have hr_le_one : r ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hm_pos)]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hq_le : quadScaling (r * s) ≤ (1 / (Fintype.card κ : ℝ)) * ζ ^ 2 := by
      calc
        quadScaling (r * s) ≤ r ^ 2 * quadScaling s :=
          quadScaling_mul_le_sq hr_pos.le hr_le_one hinv_ζ_pos.le
        _ = (1 / (Fintype.card κ : ℝ)) * ζ ^ 2 := by
          have hr_sq : r ^ 2 = 1 / (Fintype.card κ : ℝ) := by
            dsimp [r]
            rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le]
          rw [hr_sq, quadScaling_quadScalingInv hζ_sq_pos.le]
    have hmono := strictMonoOn_quadScalingInv.monotoneOn
      (Set.mem_Ici.mpr (quadScaling_nonneg (r * s)))
      (Set.mem_Ici.mpr (by positivity)) hq_le
    rw [quadScalingInv_quadScaling (mul_nonneg hr_pos.le hinv_ζ_pos.le)] at hmono
    have h1 : (1 / 2 : ℝ) * Real.log k = quadScalingInv ((1 / (Fintype.card κ : ℝ)) * ζ ^ 2) := hk
    dsimp [c_const, r, s] at hmono ⊢
    rw [one_div_mul_eq_div] at hmono
    rw [mul_div_assoc]
    linarith
  have hsteps_le : shortStepSteps k μ₀ μf ≤
      Nat.ceil (c_const⁻¹ * Real.sqrt (Fintype.card κ : ℝ) * Real.log (μ₀ / μf)) := by
    rcases le_or_gt μf μ₀ with hμ_le | hμ_lt
    · apply Nat.ceil_mono
      have hlog_ratio_nn : 0 ≤ Real.log (μ₀ / μf) :=
        Real.log_nonneg ((one_le_div hμf₀).mpr hμ_le)
      have hdiv_le : Real.log (μ₀ / μf) / Real.log k ≤
          Real.log (μ₀ / μf) / (c_const / Real.sqrt (Fintype.card κ : ℝ)) :=
        div_le_div_of_nonneg_left hlog_ratio_nn
          (div_pos hc_pos (Real.sqrt_pos.mpr hm_pos)) hc_le_logk
      have hrhs_eq : Real.log (μ₀ / μf) / (c_const / Real.sqrt (Fintype.card κ : ℝ)) =
          c_const⁻¹ * Real.sqrt (Fintype.card κ : ℝ) * Real.log (μ₀ / μf) := by
        field_simp [hc_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
      linarith
    · have hlog_nonpos : Real.log (μ₀ / μf) ≤ 0 :=
        Real.log_nonpos (div_nonneg hμ₀.le hμf₀.le) ((div_le_one hμf₀).mpr hμ_lt.le)
      have hdiv_nonpos : Real.log (μ₀ / μf) / Real.log k ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hlog_nonpos hlogk_pos.le
      rw [shortStepSteps, Nat.ceil_eq_zero.mpr hdiv_nonpos]
      exact Nat.zero_le _
  -- Step 2: Inductive invariant along outer iterations
  have hinv : ∀ t : ℕ,
      let p := shortStepOuterIter W c A b k N (centeredPoint hreg μ₀) μ₀ t
      0 < p.2 ∧ p.2 = μ₀ / k ^ t ∧
      euclNorm (p.1 - centeredPoint hreg p.2) ≤ ε := by
    intro t
    induction t with
    | zero =>
      simp only [shortStepOuterIter, pow_zero, div_one, sub_self]
      refine ⟨hμ₀, trivial, ?_⟩
      have h0 : euclNorm (0 : κ → ℝ) = 0 := by
        have hsq : euclNorm (0 : κ → ℝ) ^ 2 = 0 := by simp [euclNorm_sq]
        exact sq_eq_zero_iff.mp hsq
      rw [h0]
      exact hε₀.le
    | succ t ih =>
      rcases ih with ⟨hμt_pos, hμt_eq, hnorm_t⟩
      let pt := shortStepOuterIter W c A b k N (centeredPoint hreg μ₀) μ₀ t
      let μ' := pt.2 / k
      have hμ'_pos : 0 < μ' := div_pos hμt_pos hk_pos
      have hμ'_eq : μ' = μ₀ / k ^ (t + 1) := by
        dsimp [μ']
        rw [hμt_eq, pow_succ, div_div]
      -- Bound centeredDivergence hreg μ' pt.1 ≤ θ
      have hcp_dist : euclNorm (centeredPoint hreg pt.2 - centeredPoint hreg μ') ≤ ζ := by
        have h1 := (norm_sq_le_divergence_le_quadScaling
          (centeredPoint hreg pt.2) (centeredPoint hreg μ')).1
        have h2 := divergence_centeredPoint_le hreg hμt_pos hμ'_pos
        have hratio : pt.2 / μ' = k := by
          dsimp [μ', pt]
          field_simp [hμt_pos.ne', hk_pos.ne']
        rw [hratio] at h2
        have hlog_eq : (1 / 2 : ℝ) * Real.log k =
            quadScalingInv ((1 / (Fintype.card κ : ℝ)) * ζ ^ 2) := hk
        rw [hlog_eq, quadScaling_quadScalingInv (by positivity)] at h2
        have hsq_le : euclNorm (centeredPoint hreg pt.2 - centeredPoint hreg μ') ^ 2 ≤ ζ ^ 2 := by
          have hmul : (Fintype.card κ : ℝ) * ((1 / (Fintype.card κ : ℝ)) * ζ ^ 2) = ζ ^ 2 := by
            field_simp [hm_pos.ne']
          linarith
        nlinarith [euclNorm_nonneg (centeredPoint hreg pt.2 - centeredPoint hreg μ')]
      have htri : euclNorm (centeredPoint hreg μ' - pt.1) ≤ quadScalingInv θ := by
        have hsub : centeredPoint hreg μ' - pt.1 =
            (centeredPoint hreg μ' - centeredPoint hreg pt.2) +
              (centeredPoint hreg pt.2 - pt.1) := by ring
        have hnorm_tri : euclNorm (centeredPoint hreg μ' - pt.1) ≤
            euclNorm (centeredPoint hreg μ' - centeredPoint hreg pt.2) +
              euclNorm (centeredPoint hreg pt.2 - pt.1) := by
          rw [hsub]
          exact norm_add_le (WithLp.toLp 2 (centeredPoint hreg μ' - centeredPoint hreg pt.2))
            (WithLp.toLp 2 (centeredPoint hreg pt.2 - pt.1))
        have hsym1 : euclNorm (centeredPoint hreg μ' - centeredPoint hreg pt.2) =
            euclNorm (centeredPoint hreg pt.2 - centeredPoint hreg μ') := by
          have : centeredPoint hreg μ' - centeredPoint hreg pt.2 =
              -(centeredPoint hreg pt.2 - centeredPoint hreg μ') := by ring
          rw [this]
          exact norm_neg (WithLp.toLp 2 (centeredPoint hreg pt.2 - centeredPoint hreg μ'))
        have hsym2 : euclNorm (centeredPoint hreg pt.2 - pt.1) =
            euclNorm (pt.1 - centeredPoint hreg pt.2) := by
          have : centeredPoint hreg pt.2 - pt.1 = -(pt.1 - centeredPoint hreg pt.2) := by ring
          rw [this]
          exact norm_neg (WithLp.toLp 2 (pt.1 - centeredPoint hreg pt.2))
        dsimp [ζ] at hcp_dist
        linarith
      have hdiv_le_θ : centeredDivergence hreg μ' pt.1 ≤ θ := by
        have h1 := (norm_sq_le_divergence_le_quadScaling (centeredPoint hreg μ') pt.1).2
        have hmono := strictMonoOn_quadScaling.monotoneOn
          (Set.mem_Ici.mpr (euclNorm_nonneg _))
          (Set.mem_Ici.mpr (quadScalingInv_nonneg hθ₀.le)) htri
        rw [quadScaling_quadScalingInv hθ₀.le] at hmono
        exact h1.trans hmono
      have hquad_N := fullNewtonIter_quadratic_conv hreg hμ'_pos hdiv_le_θ hθ_half N
      have hsq_N : euclNorm (fullNewtonIter W c A b μ' pt.1 N - centeredPoint hreg μ') ^ 2 ≤
          ε ^ 2 := by
        have h1 := (norm_sq_le_divergence_le_quadScaling
          (centeredPoint hreg μ') (fullNewtonIter W c A b μ' pt.1 N)).1
        have hsym : euclNorm (fullNewtonIter W c A b μ' pt.1 N - centeredPoint hreg μ') ^ 2 =
            euclNorm (centeredPoint hreg μ' - fullNewtonIter W c A b μ' pt.1 N) ^ 2 := by
          simp only [euclNorm_sq, Pi.sub_apply]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [centeredDivergence_def] at hquad_N
        linarith
      refine ⟨hμ'_pos, hμ'_eq, ?_⟩
      change euclNorm (fullNewtonIter W c A b μ' pt.1 N - centeredPoint hreg μ') ≤ ε
      nlinarith [euclNorm_nonneg (fullNewtonIter W c A b μ' pt.1 N - centeredPoint hreg μ'), hε₀.le]
  -- Step 3: Terminal μ_T ≤ μ_f
  let T := shortStepSteps k μ₀ μf
  have hT_bound : Real.log (μ₀ / μf) / Real.log k ≤ (T : ℝ) := Nat.le_ceil _
  have hμT_le : μ₀ / k ^ T ≤ μf := by
    have hlog_le : Real.log (μ₀ / μf) ≤ (T : ℝ) * Real.log k :=
      (div_le_iff₀ hlogk_pos).mp hT_bound
    rw [← Real.log_pow] at hlog_le
    have hexp_le : μ₀ / μf ≤ k ^ T :=
      (Real.log_le_log_iff (div_pos hμ₀ hμf₀) (pow_pos hk_pos T)).mp hlog_le
    rw [div_le_iff₀ hμf₀] at hexp_le
    rw [div_le_iff₀ (pow_pos hk_pos T)]
    linarith
  rcases hinv T with ⟨_, hμT_eq, hnorm_T⟩
  refine ⟨Nat.mul_le_mul_left N hsteps_le, hnorm_T, ?_⟩
  change (shortStepOuterIter W c A b k N (centeredPoint hreg μ₀) μ₀ T).2 ≤ μf
  rw [hμT_eq]
  exact hμT_le

end ShortStepAlg

omit [Fintype ι] in
/-- Joint non-vacuity of the short-step parameter selection criteria: for
any nonempty finite constraint index type `κ`, there exist parameters `(θ, ε, k, N)` satisfying
all hypotheses of `shortStep_complexity_and_accuracy`. -/
theorem exists_shortStep_params [Nonempty κ] :
    ∃ (θ ε k : ℝ) (N : ℕ),
      0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < ε ∧ ε < quadScalingInv θ ∧ 1 < k ∧
      θ ^ (2 ^ N) ≤ ε ^ 2 ∧
      (1 / 2 : ℝ) * Real.log k =
        quadScalingInv ((1 / (Fintype.card κ : ℝ)) * (quadScalingInv θ - ε) ^ 2) := by
  let θ : ℝ := 1 / 2
  have hθ₀ : 0 < θ := by norm_num [θ]
  have hθ_half : θ ≤ 1 / 2 := le_rfl
  have hqinv_pos : 0 < quadScalingInv θ := by
    have h0 : quadScalingInv 0 = 0 := quadScalingInv_zero
    rw [← h0]
    exact strictMonoOn_quadScalingInv (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ₀.le) hθ₀
  let ε : ℝ := quadScalingInv θ / 2
  have hε₀ : 0 < ε := half_pos hqinv_pos
  have hε_lt : ε < quadScalingInv θ := half_lt_self hqinv_pos
  have hm_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have harg_pos : 0 < (1 / (Fintype.card κ : ℝ)) * (quadScalingInv θ - ε) ^ 2 := by
    have hsub : 0 < quadScalingInv θ - ε := sub_pos.mpr hε_lt
    positivity
  have hqarg_pos : 0 < quadScalingInv ((1 / (Fintype.card κ : ℝ)) * (quadScalingInv θ -
    ε) ^ 2) := by
    rw [← quadScalingInv_zero]
    exact strictMonoOn_quadScalingInv (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr harg_pos.le) harg_pos
  let k : ℝ :=
    Real.exp (2 * quadScalingInv ((1 / (Fintype.card κ : ℝ)) * (quadScalingInv θ - ε) ^ 2))
  have hk_gt_one : 1 < k := Real.one_lt_exp_iff.mpr (by linarith)
  have hk_eq : (1 / 2 : ℝ) * Real.log k =
      quadScalingInv ((1 / (Fintype.card κ : ℝ)) * (quadScalingInv θ - ε) ^ 2) := by
    dsimp [k]
    rw [Real.log_exp]
    ring
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN_lt⟩ := (htend.eventually (gt_mem_nhds (sq_pos_of_pos hε₀))).exists
  have hN_le : θ ^ (2 ^ N) ≤ ε ^ 2 := by
    have hpow : (1 / 2 : ℝ) ^ (2 ^ N) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le
    exact hpow.trans hN_lt.le
  exact ⟨θ, ε, k, N, hθ₀, hθ_half, hε₀, hε_lt, hk_gt_one, hN_le, hk_eq⟩

end ShortStep

end Papers.arxiv_2212_02294
