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
public import Papers.arxiv_2212_02294.NewtonStep

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Step-Size Rule, Global Convergence, and Quadratic Convergence

This module formalizes Sections 2.1–2.3 of Frank Permenter, *Log-domain interior-point methods
for convex
quadratic programming*, `arXiv:2212.02294` (submitted 2022-12-05), building on the log-domain
divergence API in `Papers.arxiv_2212_02294.Divergence`:

- `Papers.arxiv_2212_02294.deriv_lineDivergence_zero_le`,
  `Papers.arxiv_2212_02294.secondDeriv_lineDivergence_le`,
  `Papers.arxiv_2212_02294.sSup_secondDeriv_lineDivergence_le`: directional derivative bounds
  along the Newton direction.
- `Papers.arxiv_2212_02294.dampedStepAlpha`,
  `Papers.arxiv_2212_02294.lineDivergence_inv_alpha_lt`,
  `Papers.arxiv_2212_02294.lineDivergence_one_le_of_alpha_eq_one`: strict descent and
  full-step contraction of the adaptive step-size rule.
- `Papers.arxiv_2212_02294.dampedNewtonIter`,
  `Papers.arxiv_2212_02294.tendsto_dampedNewtonIter_centeredPoint`: global convergence of
  damped Newton iterations to $\hat v(\mu)$ from any starting point.
- `Papers.arxiv_2212_02294.norm_newtonDir_sq_le`: norm bound $\|d(v, \mu)\|_2^2 \le
  h_\mu(v)(1 + \|d(v, \mu)\|_2)$.
- `Papers.arxiv_2212_02294.fullNewtonIter`,
  `Papers.arxiv_2212_02294.fullNewtonIter_quadratic_conv`: local quadratic convergence
  of full Newton steps.

All results are proved under standard Lean axioms.

## Formalization Notes

None in these results.
-/

@[expose] public section

namespace Papers.arxiv_2212_02294

open Matrix Set Filter
open scoped BigOperators Topology

private lemma exp_add_exp_neg_sub_two_nonneg (t : ℝ) :
    0 ≤ Real.exp t + Real.exp (-t) - 2 := by
  rw [← quadScaling_eq_exp]
  exact quadScaling_nonneg t

private lemma add_pow_ge_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ {n : ℕ}, 1 ≤ n → u ^ n + v ^ n ≤ (u + v) ^ n
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := add_pow_ge_of_nonneg hu hv (by omega : 1 ≤ n + 1)
    have hun : 0 ≤ u ^ (n + 1) := pow_nonneg hu _
    have hvn : 0 ≤ v ^ (n + 1) := pow_nonneg hv _
    calc
      u ^ (n + 2) + v ^ (n + 2) = u * u ^ (n + 1) + v * v ^ (n + 1) := by ring
      _ ≤ (u + v) * u ^ (n + 1) + (u + v) * v ^ (n + 1) := by nlinarith
      _ = (u + v) * (u ^ (n + 1) + v ^ (n + 1)) := by ring
      _ ≤ (u + v) * (u + v) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (u + v) ^ (n + 2) := by ring

private lemma sum_pow_le_pow_sum {κ : Type*} [Fintype κ] {a : κ → ℝ} (ha : ∀ i : κ, 0 ≤ a i)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : κ, a i ^ n ≤ (∑ i : κ, a i) ^ n := by
  classical
  have hfin : ∀ s : Finset κ, ∑ i ∈ s, a i ^ n ≤ (∑ i ∈ s, a i) ^ n := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (zero_pow (by omega)).symm.le
    | @insert x s hx ih =>
      calc
        ∑ i ∈ insert x s, a i ^ n = a x ^ n + ∑ i ∈ s, a i ^ n := Finset.sum_insert hx
        _ ≤ a x ^ n + (∑ i ∈ s, a i) ^ n := add_le_add_right ih (a x ^ n)
        _ ≤ (a x + ∑ i ∈ s, a i) ^ n :=
          add_pow_ge_of_nonneg (ha x) (Finset.sum_nonneg fun i _ ↦ ha i) hn
        _ = (∑ i ∈ insert x s, a i) ^ n := by rw [Finset.sum_insert hx]
  exact hfin Finset.univ

section StepSizeAndConvergence

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Line restriction `f(t) := h_μ(v + t · d(v, μ))` from Section 2.1. -/
noncomputable def lineDivergence
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) (μ t : ℝ) : ℝ :=
  centeredDivergence hreg μ (v + t • newtonDir W c A b v μ)

/-- Closed-form first derivative `f'(t)` along the Newton direction. -/
noncomputable def lineDivergenceDeriv
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) (μ t : ℝ) : ℝ :=
  let d := newtonDir W c A b v μ
  let vhat := centeredPoint hreg μ
  ∑ i : κ, d i * (Real.exp (v i + t * d i - vhat i) - Real.exp (vhat i - v i - t * d i))

/-- Closed-form second derivative `f''(t)` along the Newton direction. -/
noncomputable def lineDivergenceSecondDeriv
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) (μ t : ℝ) : ℝ :=
  let d := newtonDir W c A b v μ
  let vhat := centeredPoint hreg μ
  ∑ i : κ, d i ^ 2 * (Real.exp (v i + t * d i - vhat i) + Real.exp (vhat i - v i - t * d i))

theorem hasDerivAt_lineDivergence
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) (μ t : ℝ) :
    HasDerivAt (lineDivergence hreg v μ) (lineDivergenceDeriv hreg v μ t) t := by
  let d := newtonDir W c A b v μ
  let vhat := centeredPoint hreg μ
  have heq : lineDivergence hreg v μ = fun s : ℝ ↦
      ∑ i : κ, (Real.exp (v i + s * d i - vhat i) + Real.exp (vhat i - v i - s * d i) - 2) := by
    ext s
    simp only [lineDivergence, centeredDivergence_def, divergence_eq_sum_exp, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, d, vhat]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he1 : centeredPoint hreg μ i - (v i + s * newtonDir W c A b v μ i) =
        centeredPoint hreg μ i - v i - s * newtonDir W c A b v μ i := by ring
    rw [he1, add_comm (Real.exp (centeredPoint hreg μ i - v i - s * newtonDir W c A b v μ i))]
  rw [heq]
  have h_each (i : κ) : HasDerivAt
      (fun s : ℝ ↦ Real.exp (v i + s * d i - vhat i) + Real.exp (vhat i - v i - s * d i) - 2)
      (d i * (Real.exp (v i + t * d i - vhat i) - Real.exp (vhat i - v i - t * d i))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ v i + s * d i - vhat i) (d i) t :=
      ((((hasDerivAt_id t).mul_const (d i)).const_add (v i)).sub_const (vhat i)).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ vhat i - v i - s * d i) (-d i) t :=
      (((hasDerivAt_id t).mul_const (d i)).const_sub (vhat i - v i)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp _).comp t h1 |>.add
      ((Real.hasDerivAt_exp _).comp t h2)).sub_const 2).congr_deriv (by ring)
  exact HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ h_each i

theorem hasDerivAt_lineDivergenceDeriv
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) (μ t : ℝ) :
    HasDerivAt (lineDivergenceDeriv hreg v μ) (lineDivergenceSecondDeriv hreg v μ t) t := by
  let d := newtonDir W c A b v μ
  let vhat := centeredPoint hreg μ
  have h_each (i : κ) : HasDerivAt
      (fun s : ℝ ↦ d i * (Real.exp (v i + s * d i - vhat i) - Real.exp (vhat i - v i - s * d i)))
      (d i ^ 2 * (Real.exp (v i + t * d i - vhat i) + Real.exp (vhat i - v i - t * d i))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ v i + s * d i - vhat i) (d i) t :=
      ((((hasDerivAt_id t).mul_const (d i)).const_add (v i)).sub_const (vhat i)).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ vhat i - v i - s * d i) (-d i) t :=
      (((hasDerivAt_id t).mul_const (d i)).const_sub (vhat i - v i)).congr_deriv (by ring)
    exact ((((Real.hasDerivAt_exp _).comp t h1).sub
      ((Real.hasDerivAt_exp _).comp t h2)).const_mul (d i)).congr_deriv (by ring)
  exact HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ h_each i

/-- Lemma 2.2(a): `f'(0) ≤ -(f(0) + ‖d‖₂²)`. -/
theorem deriv_lineDivergence_zero_le
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    deriv (lineDivergence hreg v μ) 0 ≤
      -(lineDivergence hreg v μ 0 + euclNorm (newtonDir W c A b v μ) ^ 2) := by
  rw [(hasDerivAt_lineDivergence hreg v μ 0).deriv]
  let d := newtonDir W c A b v μ
  let x := newtonPoint W c A b v μ
  let vhat := centeredPoint hreg μ
  let xhat := centeredPrimal hreg μ
  let k := Real.sqrt μ
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hμ
  have hcp := isLogCentralPathPoint_centeredPoint hreg hμ
  have hnd := isNewtonDirection_newtonDir hreg v hμ
  -- p := ⟪w⁻¹ ∘ (1 - d) - ŵ⁻¹, w ∘ (1 + d) - ŵ⟫
  let lhsVec : κ → ℝ := fun i ↦ Real.exp (-v i) * (1 - d i) - Real.exp (-vhat i)
  let rhsVec : κ → ℝ := fun i ↦ Real.exp (v i) * (1 + d i) - Real.exp (vhat i)
  have hlhs_eq : k • lhsVec = A *ᵥ (x - xhat) := by
    ext i
    have h1 := congr_fun hnd.2 i
    have h2 := congr_fun hcp.2 i
    simp only [lhsVec, k, x, d, vhat, xhat, Pi.smul_apply, Pi.mul_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.add_apply, vecExp_apply, smul_eq_mul, Matrix.mulVec_sub] at h1 h2 ⊢
    linarith
  have hrhs_eq : k • (Aᵀ *ᵥ rhsVec) = W *ᵥ (x - xhat) := by
    ext j
    have h1 := congr_fun hnd.1 j
    have h2 := congr_fun hcp.1 j
    have hvec1 : vecExp v + vecExp v * d = fun i ↦ Real.exp (v i) * (1 + d i) := by
      ext i
      simp only [Pi.add_apply, Pi.mul_apply, vecExp_apply]
      ring
    have hvec2 : vecExp vhat = fun i ↦ Real.exp (vhat i) := rfl
    rw [hvec1] at h1
    rw [hvec2] at h2
    simp only [rhsVec, k, x, d, vhat, xhat, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul, Matrix.mulVec_sub] at h1 h2 ⊢
    have hlin : Aᵀ *ᵥ (fun i ↦ Real.exp (v i) * (1 + d i) - Real.exp (vhat i)) =
        Aᵀ *ᵥ (fun i ↦ Real.exp (v i) * (1 + d i)) - Aᵀ *ᵥ (fun i ↦ Real.exp (vhat i)) := by
      rw [← Matrix.mulVec_sub]
      rfl
    have hlinj := congr_fun hlin j
    simp only [Pi.sub_apply] at hlinj
    rw [hlinj]
    nlinarith
  have hp_nonneg : 0 ≤ lhsVec ⬝ᵥ rhsVec := by
    have hk_sq : 0 < k ^ 2 := sq_pos_of_pos hk_pos
    have hquad : 0 ≤ (x - xhat) ⬝ᵥ (W *ᵥ (x - xhat)) := by
      simpa using hreg.posSemidef_W.dotProduct_mulVec_nonneg (x - xhat)
    have hid : k ^ 2 * (lhsVec ⬝ᵥ rhsVec) = (x - xhat) ⬝ᵥ (W *ᵥ (x - xhat)) := by
      calc
        k ^ 2 * (lhsVec ⬝ᵥ rhsVec) = (k • lhsVec) ⬝ᵥ (k • rhsVec) := by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (A *ᵥ (x - xhat)) ⬝ᵥ (k • rhsVec) := by rw [hlhs_eq]
        _ = (k • rhsVec) ⬝ᵥ (A *ᵥ (x - xhat)) := dotProduct_comm _ _
        _ = ((k • rhsVec) ᵥ* A) ⬝ᵥ (x - xhat) := Matrix.dotProduct_mulVec _ _ _
        _ = (Aᵀ *ᵥ (k • rhsVec)) ⬝ᵥ (x - xhat) := by rw [Matrix.mulVec_transpose]
        _ = (x - xhat) ⬝ᵥ (Aᵀ *ᵥ (k • rhsVec)) := dotProduct_comm _ _
        _ = (x - xhat) ⬝ᵥ (W *ᵥ (x - xhat)) := by rw [Matrix.mulVec_smul, hrhs_eq]
    nlinarith
  have hp_expand : lhsVec ⬝ᵥ rhsVec =
      -(lineDivergence hreg v μ 0 + euclNorm d ^ 2) - lineDivergenceDeriv hreg v μ 0 := by
    simp only [lhsVec, rhsVec, lineDivergence, lineDivergenceDeriv, centeredDivergence_def,
      divergence_eq_sum_exp, euclNorm_sq, dotProduct, zero_smul, add_zero, zero_mul, sub_zero]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he1 : Real.exp (-v i) * Real.exp (v i) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have he2 : Real.exp (-v i) * Real.exp (vhat i) = Real.exp (vhat i - v i) := by
      rw [← Real.exp_add, neg_add_eq_sub]
    have he3 : Real.exp (-vhat i) * Real.exp (v i) = Real.exp (v i - vhat i) := by
      rw [← Real.exp_add, neg_add_eq_sub]
    have he4 : Real.exp (-vhat i) * Real.exp (vhat i) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      (Real.exp (-v i) * (1 - d i) - Real.exp (-vhat i)) *
          (Real.exp (v i) * (1 + d i) - Real.exp (vhat i)) =
        (Real.exp (-v i) * Real.exp (v i)) * (1 - d i ^ 2) -
          (Real.exp (-v i) * Real.exp (vhat i)) * (1 - d i) -
          (Real.exp (-vhat i) * Real.exp (v i)) * (1 + d i) +
          (Real.exp (-vhat i) * Real.exp (vhat i)) := by ring
      _ = 1 * (1 - d i ^ 2) - Real.exp (vhat i - v i) * (1 - d i) -
          Real.exp (v i - vhat i) * (1 + d i) + 1 := by rw [he1, he2, he3, he4]
      _ = -(Real.exp (vhat i - v i) + Real.exp (v i - vhat i) - 2 + d i ^ 2) -
          d i * (Real.exp (v i - vhat i) - Real.exp (vhat i - v i)) := by ring
  linarith

/-- Lemma 2.2(b): `f''(t) ≤ ‖d‖_∞² f(t) + 2 ‖d‖₂²`. -/
theorem secondDeriv_lineDivergence_le
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) (μ t : ℝ) :
    deriv (deriv (lineDivergence hreg v μ)) t ≤
      ‖newtonDir W c A b v μ‖ ^ 2 * lineDivergence hreg v μ t +
        2 * euclNorm (newtonDir W c A b v μ) ^ 2 := by
  have heq1 : deriv (lineDivergence hreg v μ) = lineDivergenceDeriv hreg v μ :=
    funext fun s ↦ (hasDerivAt_lineDivergence hreg v μ s).deriv
  rw [heq1, (hasDerivAt_lineDivergenceDeriv hreg v μ t).deriv]
  let d := newtonDir W c A b v μ
  let vhat := centeredPoint hreg μ
  simp only [lineDivergenceSecondDeriv, lineDivergence, centeredDivergence_def,
    divergence_eq_sum_exp, euclNorm_sq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hd_sq : d i ^ 2 ≤ ‖d‖ ^ 2 := by
    have habs : |d i| ≤ ‖d‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm d i
    nlinarith [abs_nonneg (d i), norm_nonneg d, sq_abs (d i)]
  have hterm_nn : 0 ≤ Real.exp (vhat i - (v i + t * d i)) +
      Real.exp (v i + t * d i - vhat i) - 2 := by
    have h := exp_add_exp_neg_sub_two_nonneg (vhat i - (v i + t * d i))
    have hneg : -(vhat i - (v i + t * d i)) = v i + t * d i - vhat i := by ring
    rwa [hneg] at h
  have hneg : vhat i - (v i + t * d i) = vhat i - v i - t * d i := by ring
  rw [← hneg]
  nlinarith

theorem secondDeriv_lineDivergence_nonneg
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) (μ t : ℝ) :
    0 ≤ deriv (deriv (lineDivergence hreg v μ)) t := by
  have heq1 : deriv (lineDivergence hreg v μ) = lineDivergenceDeriv hreg v μ :=
    funext fun s ↦ (hasDerivAt_lineDivergence hreg v μ s).deriv
  rw [heq1, (hasDerivAt_lineDivergenceDeriv hreg v μ t).deriv]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (sq_nonneg _) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem convexOn_lineDivergence
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) (μ : ℝ) :
    ConvexOn ℝ Set.univ (lineDivergence hreg v μ) := by
  have heq1 : deriv (lineDivergence hreg v μ) = lineDivergenceDeriv hreg v μ :=
    funext fun s ↦ (hasDerivAt_lineDivergence hreg v μ s).deriv
  have hcont : ContinuousOn (lineDivergence hreg v μ) Set.univ :=
    fun t _ ↦ (hasDerivAt_lineDivergence hreg v μ t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (lineDivergence hreg v μ) (interior Set.univ) :=
    fun t _ ↦ (hasDerivAt_lineDivergence hreg v μ t).differentiableAt.differentiableWithinAt
  have hdiff' : DifferentiableOn ℝ (deriv (lineDivergence hreg v μ)) (interior Set.univ) := by
    rw [heq1]
    exact fun t _ ↦
      (hasDerivAt_lineDivergenceDeriv hreg v μ t).differentiableAt.differentiableWithinAt
  exact convexOn_of_deriv2_nonneg convex_univ hcont hdiff hdiff'
    (fun t _ ↦ secondDeriv_lineDivergence_nonneg hreg v μ t)

/-- Lemma 2.2(c):
`sup_{ζ ∈ [a, b]} f''(ζ) ≤ max_{ζ ∈ {a, b}} (‖d‖_∞² f(ζ) + 2 ‖d‖₂²)`. -/
theorem sSup_secondDeriv_lineDivergence_le
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) (μ : ℝ) {a b_pt : ℝ} (hab : a ≤ b_pt) :
    sSup ((fun ζ ↦ deriv (deriv (lineDivergence hreg v μ)) ζ) '' Set.Icc a b_pt) ≤
      max (‖newtonDir W c A b v μ‖ ^ 2 * lineDivergence hreg v μ a +
          2 * euclNorm (newtonDir W c A b v μ) ^ 2)
        (‖newtonDir W c A b v μ‖ ^ 2 * lineDivergence hreg v μ b_pt +
          2 * euclNorm (newtonDir W c A b v μ) ^ 2) := by
  refine csSup_le (Set.Nonempty.image _ (Set.nonempty_Icc.mpr hab)) ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  have hconv := convexOn_lineDivergence hreg v μ
  have hf_le : lineDivergence hreg v μ ζ ≤
      max (lineDivergence hreg v μ a) (lineDivergence hreg v μ b_pt) :=
    hconv.le_max_of_mem_Icc (Set.mem_univ a) (Set.mem_univ b_pt) hζ
  have h2 := secondDeriv_lineDivergence_le hreg v μ ζ
  have hd_nn : 0 ≤ ‖newtonDir W c A b v μ‖ ^ 2 := sq_nonneg _
  rcases le_total (lineDivergence hreg v μ a) (lineDivergence hreg v μ b_pt) with hle | hle
  · rw [max_eq_right hle] at hf_le
    exact h2.trans (le_max_of_le_right (by nlinarith))
  · rw [max_eq_left hle] at hf_le
    exact h2.trans (le_max_of_le_left (by nlinarith))

private lemma lineDivergence_taylor_upper
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    lineDivergence hreg v μ t ≤
      lineDivergence hreg v μ 0 -
        t * (lineDivergence hreg v μ 0 + euclNorm (newtonDir W c A b v μ) ^ 2) +
        (1 / 2 : ℝ) *
          (‖newtonDir W c A b v μ‖ ^ 2 *
              max (lineDivergence hreg v μ 0) (lineDivergence hreg v μ t) +
            2 * euclNorm (newtonDir W c A b v μ) ^ 2) * t ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let f := lineDivergence hreg v μ
    let f' := lineDivergenceDeriv hreg v μ
    let f'' := lineDivergenceSecondDeriv hreg v μ
    let F : ℝ → ℝ := fun s ↦ f t - f s - f' s * (t - s)
    let G : ℝ → ℝ := fun s ↦ (t - s) ^ 2
    have hF_deriv : ∀ s : ℝ, HasDerivAt F (-f'' s * (t - s)) s := by
      intro s
      have h1 : HasDerivAt (fun r ↦ f t - f r) (-f' s) s :=
        (hasDerivAt_lineDivergence hreg v μ s).const_sub (f t)
      have h2 : HasDerivAt (fun r ↦ f' r * (t - r))
          (f'' s * (t - s) + f' s * (-1)) s :=
        (hasDerivAt_lineDivergenceDeriv hreg v μ s).mul
          ((hasDerivAt_id s).const_sub t)
      exact (h1.sub h2).congr_deriv (by ring)
    have hG_deriv : ∀ s : ℝ, HasDerivAt G (-2 * (t - s)) s := by
      intro s
      have hm : HasDerivAt (fun r : ℝ ↦ (t - r) * (t - r))
          ((-1) * (t - s) + (t - s) * (-1)) s :=
        ((hasDerivAt_id s).const_sub t).mul ((hasDerivAt_id s).const_sub t)
      have hsq_eq : (fun r : ℝ ↦ (t - r) * (t - r)) = G := funext fun r ↦ (sq (t - r)).symm
      rw [hsq_eq] at hm
      exact hm.congr_deriv (by ring)
    obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (fun s ↦ -f'' s * (t - s))
      ht_pos (fun s _ ↦ (hF_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hF_deriv s)
      G (fun s ↦ -2 * (t - s))
      (fun s _ ↦ (hG_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hG_deriv s)
    have hFt : F t = 0 := by simp [F]
    have hGt : G t = 0 := by simp [G]
    have hF0 : F 0 = f t - f 0 - f' 0 * t := by simp [F]
    have hG0 : G 0 = t ^ 2 := by simp [G]
    rw [hFt, hGt, hF0, hG0] at hratio
    have hrem_eq : f t = f 0 + f' 0 * t + f'' ξ * t ^ 2 / 2 := by
      have ht_sub_pos : 0 < t - ξ := sub_pos.mpr hξ.2
      have hcancel : (f t - f 0 - f' 0 * t) * 2 = f'' ξ * t ^ 2 := by
        have h1 : (-(f t - f 0 - f' 0 * t)) * (-2 * (t - ξ)) =
            (-t ^ 2) * (-f'' ξ * (t - ξ)) := by
          linarith
        have h2 : ((f t - f 0 - f' 0 * t) * 2) * (t - ξ) = (f'' ξ * t ^ 2) * (t - ξ) := by
          linarith
        exact mul_right_cancel₀ ht_sub_pos.ne' h2
      linarith
    have hf0' : f' 0 ≤ -(f 0 + euclNorm (newtonDir W c A b v μ) ^ 2) := by
      have h := deriv_lineDivergence_zero_le hreg v hμ
      rwa [(hasDerivAt_lineDivergence hreg v μ 0).deriv] at h
    have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) t := ⟨hξ.1.le, hξ.2.le⟩
    have hf''_le : f'' ξ ≤
        ‖newtonDir W c A b v μ‖ ^ 2 *
            max (f 0) (f t) +
          2 * euclNorm (newtonDir W c A b v μ) ^ 2 := by
      have hsup := sSup_secondDeriv_lineDivergence_le hreg v μ ht
      have heq1 : deriv (lineDivergence hreg v μ) = f' :=
        funext fun s ↦ (hasDerivAt_lineDivergence hreg v μ s).deriv
      have heq2 : deriv (deriv (lineDivergence hreg v μ)) ξ = f'' ξ := by
        rw [heq1, (hasDerivAt_lineDivergenceDeriv hreg v μ ξ).deriv]
      have hmem : deriv (deriv (lineDivergence hreg v μ)) ξ ∈
          (fun ζ ↦ deriv (deriv (lineDivergence hreg v μ)) ζ) '' Set.Icc 0 t := ⟨ξ, hξ_mem, rfl⟩
      have hbdd :
          BddAbove ((fun ζ ↦ deriv (deriv (lineDivergence hreg v μ)) ζ) '' Set.Icc 0 t) := by
        refine ⟨‖newtonDir W c A b v μ‖ ^ 2 * max (f 0) (f t) +
          2 * euclNorm (newtonDir W c A b v μ) ^ 2, ?_⟩
        rintro _ ⟨ζ, hζ, rfl⟩
        have hconv := convexOn_lineDivergence hreg v μ
        have hf_le := hconv.le_max_of_mem_Icc (Set.mem_univ 0) (Set.mem_univ t) hζ
        exact (secondDeriv_lineDivergence_le hreg v μ ζ).trans
          (by nlinarith [sq_nonneg ‖newtonDir W c A b v μ‖])
      have h1 := (le_csSup hbdd hmem).trans hsup
      rw [heq2] at h1
      have hmax : max (‖newtonDir W c A b v μ‖ ^ 2 * f 0 +
            2 * euclNorm (newtonDir W c A b v μ) ^ 2)
          (‖newtonDir W c A b v μ‖ ^ 2 * f t +
            2 * euclNorm (newtonDir W c A b v μ) ^ 2) =
          ‖newtonDir W c A b v μ‖ ^ 2 * max (f 0) (f t) +
            2 * euclNorm (newtonDir W c A b v μ) ^ 2 := by
        rcases le_total (f 0) (f t) with hle | hle
        · rw [max_eq_right hle, max_eq_right (by nlinarith [sq_nonneg ‖newtonDir W c A b v μ‖])]
        · rw [max_eq_left hle, max_eq_left (by nlinarith [sq_nonneg ‖newtonDir W c A b v μ‖])]
      rwa [hmax] at h1
    change f t ≤ f 0 - t * (f 0 + euclNorm (newtonDir W c A b v μ) ^ 2) +
      (1 / 2 : ℝ) * (‖newtonDir W c A b v μ‖ ^ 2 * max (f 0) (f t) +
        2 * euclNorm (newtonDir W c A b v μ) ^ 2) * t ^ 2
    have ht_sq : 0 ≤ t ^ 2 := sq_nonneg t
    have h_rhs : f 0 + f' 0 * t + f'' ξ * t ^ 2 / 2 ≤
        f 0 - t * (f 0 + euclNorm (newtonDir W c A b v μ) ^ 2) +
          (1 / 2 : ℝ) * (‖newtonDir W c A b v μ‖ ^ 2 * max (f 0) (f t) +
            2 * euclNorm (newtonDir W c A b v μ) ^ 2) * t ^ 2 := by
      nlinarith
    exact hrem_eq.trans_le h_rhs

/-- Adaptive step-size parameter `α(v) := max(1, (1 / (2β)) ‖d(v, μ)‖_∞²)` from Theorem 2.2. -/
noncomputable def dampedStepAlpha
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (β μ : ℝ) (v : κ → ℝ) : ℝ :=
  max 1 ((1 / (2 * β)) * ‖newtonDir W c A b v μ‖ ^ 2)

theorem one_le_dampedStepAlpha
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (β μ : ℝ) (v : κ → ℝ) :
    1 ≤ dampedStepAlpha W c A b β μ v :=
  le_max_left _ _

theorem dampedStepAlpha_pos
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (β μ : ℝ) (v : κ → ℝ) :
    0 < dampedStepAlpha W c A b β μ v :=
  lt_of_lt_of_le zero_lt_one (one_le_dampedStepAlpha W c A b β μ v)

/-- Theorem 2.2(a): strict descent `f(1/α) < f(0)` for `v ≠ v̂(μ)`. -/
theorem lineDivergence_inv_alpha_lt
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) {β μ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hμ : 0 < μ)
    {v : κ → ℝ} (hv : v ≠ centeredPoint hreg μ) :
    lineDivergence hreg v μ (dampedStepAlpha W c A b β μ v)⁻¹ < lineDivergence hreg v μ 0 := by
  let d := newtonDir W c A b v μ
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply hv
    rw [newtonDir_eq_zero_iff hreg v hμ] at hd0
    exact eq_centeredPoint_of_isLogCentralPathPoint hreg hμ hd0
  have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hd_eucl_pos : 0 < euclNorm d ^ 2 := by
    have h1 := piNorm_sq_le_euclNorm_sq d
    have h2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_norm_pos
    linarith
  have hf0_pos : 0 < lineDivergence hreg v μ 0 := by
    have hnn : 0 ≤ lineDivergence hreg v μ 0 := by
      simp only [lineDivergence, zero_smul, add_zero]
      exact divergence_nonneg _ _
    have hne : lineDivergence hreg v μ 0 ≠ 0 := by
      intro h0
      simp only [lineDivergence, centeredDivergence_def, zero_smul, add_zero,
        divergence_eq_zero_iff] at h0
      exact hv h0.symm
    exact lt_of_le_of_ne hnn hne.symm
  let t₀ : ℝ := (dampedStepAlpha W c A b β μ v)⁻¹
  have ht₀_pos : 0 < t₀ := inv_pos.mpr (dampedStepAlpha_pos W c A b β μ v)
  have ht₀_le_one : t₀ ≤ 1 := inv_le_one_of_one_le₀ (one_le_dampedStepAlpha W c A b β μ v)
  have ht₀_le_beta : t₀ * ((‖d‖ ^ 2 / 2) * lineDivergence hreg v μ 0 + euclNorm d ^ 2) <
      lineDivergence hreg v μ 0 + euclNorm d ^ 2 := by
    rcases le_or_gt ((1 / (2 * β)) * ‖d‖ ^ 2) 1 with hle | hgt
    · have hα : dampedStepAlpha W c A b β μ v = 1 := max_eq_left hle
      have ht₀1 : t₀ = 1 := by simp [t₀, hα]
      rw [ht₀1, one_mul]
      have hd_bound : ‖d‖ ^ 2 ≤ 2 * β := by
        rw [one_div, inv_mul_le_iff₀ (by linarith)] at hle
        linarith
      nlinarith
    · have hα : dampedStepAlpha W c A b β μ v = (1 / (2 * β)) * ‖d‖ ^ 2 := max_eq_right hgt.le
      have ht₀_eq : t₀ = 2 * β / ‖d‖ ^ 2 := by
        dsimp [t₀]
        rw [hα]
        field_simp [hd_norm_pos.ne']
      have ht₀_lt_one : t₀ < 1 := by
        rw [ht₀_eq, div_lt_one (sq_pos_of_pos hd_norm_pos)]
        rw [one_div, lt_inv_mul_iff₀ (by linarith)] at hgt
        linarith
      have hterm1 : t₀ * ((‖d‖ ^ 2 / 2) * lineDivergence hreg v μ 0) =
          β * lineDivergence hreg v μ 0 := by
        rw [ht₀_eq]
        field_simp [hd_norm_pos.ne']
      nlinarith
  by_contra hnot
  push Not at hnot
  have hf_half_lt : lineDivergence hreg v μ (t₀ / 2) < lineDivergence hreg v μ 0 := by
    have hconv := convexOn_lineDivergence hreg v μ
    have hlin : lineDivergence hreg v μ (t₀ / 2) ≤
        (1 / 2 : ℝ) * lineDivergence hreg v μ 0 + (1 / 2 : ℝ) * lineDivergence hreg v μ t₀ := by
      have hmid : (t₀ / 2 : ℝ) = (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • t₀ := by ring
      rw [hmid]
      exact hconv.2 (Set.mem_univ 0) (Set.mem_univ t₀) (by norm_num) (by norm_num) (by norm_num)
    rcases eq_or_lt_of_le hnot with heq | hgt
    · have hf'_neg : lineDivergenceDeriv hreg v μ 0 < 0 := by
        have h := deriv_lineDivergence_zero_le hreg v hμ
        rw [(hasDerivAt_lineDivergence hreg v μ 0).deriv] at h
        linarith
      obtain ⟨s, hs_pos, hs_lt_t₀, hs_lt⟩ : ∃ s : ℝ, 0 < s ∧ s < t₀ ∧
          lineDivergence hreg v μ s < lineDivergence hreg v μ 0 := by
        have hslope := (hasDerivAt_lineDivergence hreg v μ 0).tendsto_slope_zero
        have hslope_gt := hslope.mono_left
          (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')
        have hevt := hslope_gt.eventually (gt_mem_nhds hf'_neg)
        have hevt2 := hevt.and (Ioo_mem_nhdsGT ht₀_pos)
        obtain ⟨s, hs1, hs2⟩ := hevt2.exists
        refine ⟨s, hs2.1, hs2.2, ?_⟩
        simp only [smul_eq_mul, inv_mul_eq_div, zero_add] at hs1
        rw [div_lt_iff₀ hs2.1] at hs1
        linarith
      rcases le_or_gt (t₀ / 2) s with hle_s | hgt_s
      · have hcomb : (t₀ / 2 : ℝ) = (1 - (t₀ / 2) / s) • (0 : ℝ) + ((t₀ / 2) / s) • s := by
          simp only [smul_eq_mul, mul_zero, zero_add]
          exact (div_mul_cancel₀ _ hs_pos.ne').symm
        have h1 := hconv.2 (Set.mem_univ 0) (Set.mem_univ s)
          (sub_nonneg.mpr ((div_le_one hs_pos).mpr hle_s))
          (div_nonneg (by linarith) hs_pos.le)
          (sub_add_cancel _ _)
        rw [← hcomb] at h1
        simp only [smul_eq_mul] at h1
        have hratio_pos : 0 < (t₀ / 2) / s := div_pos (by linarith) hs_pos
        nlinarith
      · have hst₀_pos : 0 < t₀ - s := by linarith
        have hcomb : (t₀ / 2 : ℝ) = ((t₀ / 2) / (t₀ - s)) • s +
            (1 - (t₀ / 2) / (t₀ - s)) • t₀ := by
          simp only [smul_eq_mul]
          field_simp [hst₀_pos.ne']
          ring
        have hratio_le : (t₀ / 2) / (t₀ - s) ≤ 1 := by
          rw [div_le_one hst₀_pos]
          linarith
        have h1 := hconv.2 (Set.mem_univ s) (Set.mem_univ t₀)
          (div_nonneg (by linarith) hst₀_pos.le)
          (sub_nonneg.mpr hratio_le)
          (add_sub_cancel _ _)
        rw [← hcomb] at h1
        simp only [smul_eq_mul] at h1
        have hratio_pos : 0 < (t₀ / 2) / (t₀ - s) := div_pos (by linarith) hst₀_pos
        rw [← heq] at h1
        nlinarith
    · have hf'_neg : lineDivergenceDeriv hreg v μ 0 < 0 := by
        have h := deriv_lineDivergence_zero_le hreg v hμ
        rw [(hasDerivAt_lineDivergence hreg v μ 0).deriv] at h
        linarith
      have hslope := (hasDerivAt_lineDivergence hreg v μ 0).tendsto_slope_zero
      have hslope_gt := hslope.mono_left
        (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')
      have hevt := hslope_gt.eventually (gt_mem_nhds hf'_neg)
      have hevt2 := hevt.and (Ioo_mem_nhdsGT ht₀_pos)
      obtain ⟨s, hs1, hs2⟩ := hevt2.exists
      simp only [smul_eq_mul, inv_mul_eq_div, zero_add] at hs1
      rw [div_lt_iff₀ hs2.1] at hs1
      exfalso
      have hcont_on : ContinuousOn (lineDivergence hreg v μ) (Set.Icc s t₀) :=
        fun x _ ↦ (hasDerivAt_lineDivergence hreg v μ x).continuousAt.continuousWithinAt
      obtain ⟨that, hthat_mem, hthat_eq⟩ := intermediate_value_Icc hs2.2.le hcont_on
        ⟨by linarith, hnot⟩
      have hthat_pos : 0 < that := lt_of_lt_of_le hs2.1 hthat_mem.1
      have htay := lineDivergence_taylor_upper hreg v hμ hthat_pos.le
      rw [hthat_eq, max_self] at htay
      have hquad : that * ((‖d‖ ^ 2 / 2) * lineDivergence hreg v μ 0 + euclNorm d ^ 2) ≥
          lineDivergence hreg v μ 0 + euclNorm d ^ 2 := by
        have hmul : 0 ≤ that * (that * ((‖d‖ ^ 2 / 2) * lineDivergence hreg v μ 0 +
            euclNorm d ^ 2) - (lineDivergence hreg v μ 0 + euclNorm d ^ 2)) := by
          dsimp [d] at htay ⊢
          linarith
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hthat_pos)
      have hle_t₀ : that * ((‖d‖ ^ 2 / 2) * lineDivergence hreg v μ 0 + euclNorm d ^ 2) ≤
          t₀ * ((‖d‖ ^ 2 / 2) * lineDivergence hreg v μ 0 + euclNorm d ^ 2) :=
        mul_le_mul_of_nonneg_right hthat_mem.2 (by positivity)
      linarith
  have hcont_on : ContinuousOn (lineDivergence hreg v μ) (Set.Icc (t₀ / 2) t₀) :=
    fun x _ ↦ (hasDerivAt_lineDivergence hreg v μ x).continuousAt.continuousWithinAt
  obtain ⟨that, hthat_mem, hthat_eq⟩ := intermediate_value_Icc (by linarith) hcont_on
    ⟨hf_half_lt.le, hnot⟩
  have hthat_pos : 0 < that := by linarith [hthat_mem.1]
  have htay := lineDivergence_taylor_upper hreg v hμ hthat_pos.le
  rw [hthat_eq, max_self] at htay
  have hquad : that * ((‖d‖ ^ 2 / 2) * lineDivergence hreg v μ 0 + euclNorm d ^ 2) ≥
      lineDivergence hreg v μ 0 + euclNorm d ^ 2 := by
    have hmul : 0 ≤ that * (that * ((‖d‖ ^ 2 / 2) * lineDivergence hreg v μ 0 +
        euclNorm d ^ 2) - (lineDivergence hreg v μ 0 + euclNorm d ^ 2)) := by
      dsimp [d] at htay ⊢
      linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hthat_pos)
  have hle_t₀ : that * ((‖d‖ ^ 2 / 2) * lineDivergence hreg v μ 0 + euclNorm d ^ 2) ≤
      t₀ * ((‖d‖ ^ 2 / 2) * lineDivergence hreg v μ 0 + euclNorm d ^ 2) :=
    mul_le_mul_of_nonneg_right hthat_mem.2 (by positivity)
  linarith

/-- Theorem 2.2(b): when `α = 1`,
`f(1) ≤ \frac{1}{2} ‖d‖_∞² f(0) ≤ β f(0)`. -/
theorem lineDivergence_one_le_of_alpha_eq_one
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) {β μ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hμ : 0 < μ)
    (v : κ → ℝ) (hα : dampedStepAlpha W c A b β μ v = 1) :
    lineDivergence hreg v μ 1 ≤
      (1 / 2 : ℝ) * ‖newtonDir W c A b v μ‖ ^ 2 * lineDivergence hreg v μ 0 ∧
    (1 / 2 : ℝ) * ‖newtonDir W c A b v μ‖ ^ 2 * lineDivergence hreg v μ 0 ≤
      β * lineDivergence hreg v μ 0 := by
  let d := newtonDir W c A b v μ
  have hd_bound : ‖d‖ ^ 2 ≤ 2 * β := by
    have h1 : (1 / (2 * β)) * ‖d‖ ^ 2 ≤ 1 := by
      have hmax : (1 / (2 * β)) * ‖d‖ ^ 2 ≤ dampedStepAlpha W c A b β μ v := le_max_right _ _
      linarith
    rw [one_div, inv_mul_le_iff₀ (by linarith)] at h1
    linarith
  have hf0_nn : 0 ≤ lineDivergence hreg v μ 0 := by
    simp only [lineDivergence, zero_smul, add_zero]
    exact divergence_nonneg _ _
  have hf1_le_f0 : lineDivergence hreg v μ 1 ≤ lineDivergence hreg v μ 0 := by
    by_cases hv : v = centeredPoint hreg μ
    · subst hv
      have hd0 : d = 0 := newtonDir_centeredPoint hreg hμ
      simp [lineDivergence, d, hd0]
    · have hlt := lineDivergence_inv_alpha_lt hreg hβ₀ hβ₁ hμ hv
      rw [hα, inv_one] at hlt
      exact hlt.le
  have htay := lineDivergence_taylor_upper hreg v hμ zero_le_one
  rw [max_eq_left hf1_le_f0] at htay
  have hpart1 : lineDivergence hreg v μ 1 ≤ (1 / 2 : ℝ) * ‖d‖ ^ 2 * lineDivergence hreg v μ 0 := by
    dsimp [d] at htay ⊢
    linarith
  have hpart2 : (1 / 2 : ℝ) * ‖d‖ ^ 2 * lineDivergence hreg v μ 0 ≤
      β * lineDivergence hreg v μ 0 := by
    nlinarith
  exact ⟨hpart1, hpart2⟩

/-- One damped log-domain Newton step `v ↦ v + α(v)⁻¹ d(v, μ)`. -/
noncomputable def dampedNewtonStep
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (β μ : ℝ) (v : κ → ℝ) : κ → ℝ :=
  v + (dampedStepAlpha W c A b β μ v)⁻¹ • newtonDir W c A b v μ

/-- Damped Newton iteration sequence `v_{i+1} = v_i + α_i⁻¹ d(v_i, μ)`.
-/
noncomputable def dampedNewtonIter
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (β μ : ℝ) (v₀ : κ → ℝ) : ℕ → κ → ℝ
  | 0 => v₀
  | i + 1 => dampedNewtonStep W c A b β μ (dampedNewtonIter W c A b β μ v₀ i)

omit [DecidableEq ι] [DecidableEq κ] in
private lemma continuous_divergence_right (u : κ → ℝ) :
    Continuous (fun v : κ → ℝ ↦ divergence u v) := by
  classical
  have heq : (fun v : κ → ℝ ↦ divergence u v) =
      fun v ↦ ∑ i : κ, (Real.exp (u i - v i) + Real.exp (v i - u i) - 2) :=
    funext fun v ↦ divergence_eq_sum_exp u v
  rw [heq]
  have hfin : ∀ s : Finset κ,
      Continuous (fun v : κ → ℝ ↦ ∑ i ∈ s, (Real.exp (u i - v i) + Real.exp (v i - u i) - 2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert x s hx ih =>
      have hsum_eq : (fun v : κ → ℝ ↦
          ∑ i ∈ insert x s, (Real.exp (u i - v i) + Real.exp (v i - u i) - 2)) =
          fun v ↦ (Real.exp (u x - v x) + Real.exp (v x - u x) - 2) +
            ∑ i ∈ s, (Real.exp (u i - v i) + Real.exp (v i - u i) - 2) :=
        funext fun v ↦ Finset.sum_insert hx
      rw [hsum_eq]
      have h1 : Continuous (fun v : κ → ℝ ↦ Real.exp (u x - v x)) :=
        Real.continuous_exp.comp (continuous_const.sub (continuous_apply x))
      have h2 : Continuous (fun v : κ → ℝ ↦ Real.exp (v x - u x)) :=
        Real.continuous_exp.comp ((continuous_apply x).sub continuous_const)
      exact ((h1.add h2).sub continuous_const).add ih
  exact hfin Finset.univ

private lemma continuous_dampedNewtonStep
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (β μ : ℝ) :
    Continuous (dampedNewtonStep W c A b β μ) := by
  have hd := continuous_newtonDir hreg μ
  have hα : Continuous (dampedStepAlpha W c A b β μ) :=
    continuous_const.max (continuous_const.mul (hd.norm.pow 2))
  have hα_inv : Continuous (fun v : κ → ℝ ↦ (dampedStepAlpha W c A b β μ v)⁻¹) :=
    hα.inv₀ fun v ↦ (dampedStepAlpha_pos W c A b β μ v).ne'
  exact continuous_id.add (hα_inv.smul hd)

/-- Theorem 2.3: for all `0 < β < 1`, `μ > 0`, and `v₀ ∈ ℝ^m`,
the damped Newton iterates `v_{i+1} = v_i + α_i⁻¹ d(v_i, μ)` converge to `v̂(μ)`. -/
theorem tendsto_dampedNewtonIter_centeredPoint
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) {β μ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hμ : 0 < μ)
    (v₀ : κ → ℝ) :
    Tendsto (dampedNewtonIter W c A b β μ v₀) atTop (𝓝 (centeredPoint hreg μ)) := by
  let v : ℕ → κ → ℝ := dampedNewtonIter W c A b β μ v₀
  let h : ℕ → ℝ := fun i ↦ centeredDivergence hreg μ (v i)
  have hh_nonneg : ∀ i : ℕ, 0 ≤ h i := fun i ↦ divergence_nonneg _ _
  have hh_step_le : ∀ i : ℕ, h (i + 1) ≤ h i := by
    intro i
    by_cases hvi : v i = centeredPoint hreg μ
    · have hd0 : newtonDir W c A b (v i) μ = 0 := by
        rw [hvi]
        exact newtonDir_centeredPoint hreg hμ
      have hv_next : v (i + 1) = v i := by
        simp [v, dampedNewtonIter, dampedNewtonStep, hd0]
      simp [h, hv_next]
    · have hlt := lineDivergence_inv_alpha_lt hreg hβ₀ hβ₁ hμ hvi
      simpa [h, v, dampedNewtonIter, dampedNewtonStep, lineDivergence] using hlt.le
  have hh_antitone : Antitone h := antitone_nat_of_succ_le hh_step_le
  have hh_bdd : BddBelow (Set.range h) := ⟨0, by rintro _ ⟨i, rfl⟩; exact hh_nonneg i⟩
  let δ : ℝ := ⨅ i : ℕ, h i
  have hδ_nonneg : 0 ≤ δ := le_ciInf hh_nonneg
  have hh_tendsto : Tendsto h atTop (𝓝 δ) := tendsto_atTop_ciInf hh_antitone hh_bdd
  have hδ_le : ∀ i : ℕ, δ ≤ h i := fun i ↦ ciInf_le hh_bdd i
  have hh_le_h0 : ∀ i : ℕ, h i ≤ h 0 := fun i ↦ hh_antitone (Nat.zero_le i)
  have hδ_zero : δ = 0 := by
    by_contra hδ_ne
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ_ne)
    let Ω : Set (κ → ℝ) := {w : κ → ℝ | δ ≤ centeredDivergence hreg μ w ∧
      centeredDivergence hreg μ w ≤ h 0}
    have hcont_h : Continuous (centeredDivergence hreg μ) :=
      continuous_divergence_right (centeredPoint hreg μ)
    have hΩ_closed : IsClosed Ω :=
      (isClosed_le continuous_const hcont_h).inter (isClosed_le hcont_h continuous_const)
    have hΩ_bdd : Bornology.IsBounded Ω := by
      rw [Metric.isBounded_iff_subset_ball (centeredPoint hreg μ)]
      refine ⟨Real.sqrt (h 0) + 1, fun w hw ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq1 : ‖w - centeredPoint hreg μ‖ ^ 2 ≤ euclNorm (w - centeredPoint hreg μ) ^ 2 :=
        piNorm_sq_le_euclNorm_sq _
      have hsq2 : euclNorm (centeredPoint hreg μ - w) ^ 2 ≤ centeredDivergence hreg μ w :=
        (norm_sq_le_divergence_le_quadScaling (centeredPoint hreg μ) w).1
      have hnorm_id : euclNorm (w - centeredPoint hreg μ) ^ 2 =
          euclNorm (centeredPoint hreg μ - w) ^ 2 := by
        simp only [euclNorm_sq, Pi.sub_apply]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hsq : ‖w - centeredPoint hreg μ‖ ^ 2 ≤ h 0 := by
        linarith [hw.2]
      have hle_sqrt : ‖w - centeredPoint hreg μ‖ ≤ Real.sqrt (h 0) :=
        Real.le_sqrt_of_sq_le hsq
      linarith
    have hΩ_compact : IsCompact Ω := Metric.isCompact_of_isClosed_isBounded hΩ_closed hΩ_bdd
    have hv₀_mem : v₀ ∈ Ω := ⟨hδ_le 0, le_rfl⟩
    let D : (κ → ℝ) → ℝ := fun w ↦
      centeredDivergence hreg μ w - centeredDivergence hreg μ (dampedNewtonStep W c A b β μ w)
    have hD_cont : Continuous D :=
      hcont_h.sub (hcont_h.comp (continuous_dampedNewtonStep hreg β μ))
    obtain ⟨w_star, hw_star_mem, hw_star_min⟩ :=
      hΩ_compact.exists_isMinOn ⟨v₀, hv₀_mem⟩ hD_cont.continuousOn
    let D_star : ℝ := D w_star
    have hw_star_ne : w_star ≠ centeredPoint hreg μ := by
      intro heq
      have h0 : centeredDivergence hreg μ w_star = 0 := by
        rw [heq]
        exact (divergence_eq_zero_iff _ _).mpr rfl
      linarith [hw_star_mem.1]
    have hD_star_pos : 0 < D_star := by
      have hlt := lineDivergence_inv_alpha_lt hreg hβ₀ hβ₁ hμ hw_star_ne
      dsimp [D_star, D, lineDivergence, dampedNewtonStep] at hlt ⊢
      have hzero : w_star + (0 : ℝ) • newtonDir W c A b w_star μ = w_star := by simp
      rw [hzero] at hlt
      linarith
    have hh_lin : ∀ m : ℕ, h m ≤ h 0 - (m : ℝ) * D_star := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hvm_mem : v m ∈ Ω := ⟨hδ_le m, hh_le_h0 m⟩
        have hD_le : D_star ≤ D (v m) := hw_star_min hvm_mem
        have hstep : h (m + 1) ≤ h m - D_star := by
          have hvm_eq : D (v m) = h m - h (m + 1) := rfl
          linarith
        push_cast
        linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (h 0 / D_star)
    have hm_mul : h 0 < (m : ℝ) * D_star := (div_lt_iff₀ hD_star_pos).mp hm
    linarith [hh_nonneg m, hh_lin m]
  rw [hδ_zero] at hh_tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa using hh_tendsto.sqrt)
  have hsq1 : ‖v i - centeredPoint hreg μ‖ ^ 2 ≤ euclNorm (v i - centeredPoint hreg μ) ^ 2 :=
    piNorm_sq_le_euclNorm_sq _
  have hsq2 : euclNorm (centeredPoint hreg μ - v i) ^ 2 ≤ h i :=
    (norm_sq_le_divergence_le_quadScaling (centeredPoint hreg μ) (v i)).1
  have hnorm_id : euclNorm (v i - centeredPoint hreg μ) ^ 2 =
      euclNorm (centeredPoint hreg μ - v i) ^ 2 := by
    simp only [euclNorm_sq, Pi.sub_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq_hi : ‖v i - centeredPoint hreg μ‖ ^ 2 ≤ h i := by linarith
  exact Real.le_sqrt_of_sq_le hsq_hi

/-- Lemma 2.3: for all `v ∈ ℝ^m` and `μ > 0`,
`‖d(v, μ)‖₂² ≤ h_μ(v)(1 + ‖d(v, μ)‖₂)`. -/
theorem norm_newtonDir_sq_le
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    euclNorm (newtonDir W c A b v μ) ^ 2 ≤
      centeredDivergence hreg μ v * (1 + euclNorm (newtonDir W c A b v μ)) := by
  let d := newtonDir W c A b v μ
  let vhat := centeredPoint hreg μ
  let f₀ : ℝ := centeredDivergence hreg μ v
  let g : κ → ℝ := fun i ↦ Real.exp (v i - vhat i) - Real.exp (vhat i - v i)
  have hf₀_nn : 0 ≤ f₀ := divergence_nonneg _ _
  have hf'_bound : f₀ + euclNorm d ^ 2 ≤ -(g ⬝ᵥ d) := by
    have h1 := deriv_lineDivergence_zero_le hreg v hμ
    rw [(hasDerivAt_lineDivergence hreg v μ 0).deriv] at h1
    have hf0_eq : lineDivergence hreg v μ 0 = f₀ := by
      simp [lineDivergence, f₀]
    have hf'0_eq : lineDivergenceDeriv hreg v μ 0 = g ⬝ᵥ d := by
      simp only [lineDivergenceDeriv, dotProduct, g, d, vhat, zero_mul, add_zero, sub_zero]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp [d] at h1 ⊢
    linarith
  have hcs : -(g ⬝ᵥ d) ≤ euclNorm g * euclNorm d := by
    have hinner : @inner ℝ (EuclideanSpace ℝ κ) _ (WithLp.toLp 2 g) (WithLp.toLp 2 d) = g ⬝ᵥ d := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [← hinner]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hg_sq : euclNorm g ^ 2 ≤ f₀ ^ 2 + 4 * f₀ := by
    let term : κ → ℝ := fun i ↦ Real.exp (v i - vhat i) + Real.exp (vhat i - v i) - 2
    have hterm_nn : ∀ i : κ, 0 ≤ term i := by
      intro i
      dsimp [term]
      have h := exp_add_exp_neg_sub_two_nonneg (v i - vhat i)
      have hneg : -(v i - vhat i) = vhat i - v i := by ring
      rwa [hneg] at h
    have hf₀_sum : f₀ = ∑ i : κ, term i := by
      dsimp [f₀, term]
      rw [centeredDivergence_def, divergence_comm, divergence_eq_sum_exp]
    have hsum_sq : ∑ i : κ, term i ^ 2 ≤ f₀ ^ 2 := by
      rw [hf₀_sum]
      exact sum_pow_le_pow_sum hterm_nn (by omega)
    have hcoord_id : ∀ i : κ, g i ^ 2 = term i ^ 2 + 4 * term i := by
      intro i
      dsimp [g, term]
      have hexp : Real.exp (v i - vhat i) * Real.exp (vhat i - v i) = 1 := by
        rw [← Real.exp_add]
        have : v i - vhat i + (vhat i - v i) = 0 := by ring
        rw [this, Real.exp_zero]
      linear_combination -4 * hexp
    rw [euclNorm_sq]
    simp only [hcoord_id, Finset.sum_add_distrib, ← Finset.mul_sum, ← hf₀_sum]
    linarith
  have hlin : f₀ + euclNorm d ^ 2 ≤ euclNorm g * euclNorm d := hf'_bound.trans hcs
  have hsq_ineq : (f₀ + euclNorm d ^ 2) ^ 2 ≤ (f₀ ^ 2 + 4 * f₀) * euclNorm d ^ 2 := by
    have h1 : (f₀ + euclNorm d ^ 2) ^ 2 ≤ (euclNorm g * euclNorm d) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    have h2 : (euclNorm g * euclNorm d) ^ 2 = euclNorm g ^ 2 * euclNorm d ^ 2 := by ring
    nlinarith [sq_nonneg (euclNorm d)]
  have hfact : 0 ≤ (f₀ * (1 + euclNorm d) - euclNorm d ^ 2) *
      (euclNorm d ^ 2 + f₀ * (euclNorm d - 1)) := by
    have hid : (f₀ * (1 + euclNorm d) - euclNorm d ^ 2) *
        (euclNorm d ^ 2 + f₀ * (euclNorm d - 1)) =
        (f₀ ^ 2 + 4 * f₀) * euclNorm d ^ 2 - (f₀ + euclNorm d ^ 2) ^ 2 := by ring
    linarith
  by_contra hnot
  push Not at hnot
  have hfac1_neg : f₀ * (1 + euclNorm d) - euclNorm d ^ 2 < 0 := by linarith
  have hfac2_le : euclNorm d ^ 2 + f₀ * (euclNorm d - 1) ≤ 0 := by
    nlinarith
  have hd_nn : 0 ≤ euclNorm d := euclNorm_nonneg d
  nlinarith

/-- Full Newton iteration sequence `v_{i+1} = v_i + d(v_i, μ)`. -/
noncomputable def fullNewtonIter
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (μ : ℝ) (v₀ : κ → ℝ) : ℕ → κ → ℝ
  | 0 => v₀
  | i + 1 =>
    let vi := fullNewtonIter W c A b μ v₀ i
    vi + newtonDir W c A b vi μ

/-- Theorem 2.4: local quadratic convergence
`h_μ(v_i) ≤ θ^{2^i}` whenever `h_μ(v₀) ≤ θ ≤ 1 / 2`. -/
theorem fullNewtonIter_quadratic_conv
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) {μ : ℝ} (hμ : 0 < μ)
    {v₀ : κ → ℝ} {θ : ℝ} (hθ₀ : centeredDivergence hreg μ v₀ ≤ θ) (hθ_half : θ ≤ 1 / 2) :
    ∀ i : ℕ, centeredDivergence hreg μ (fullNewtonIter W c A b μ v₀ i) ≤ θ ^ (2 ^ i) := by
  have hθ_nn : 0 ≤ θ := (divergence_nonneg _ _).trans hθ₀
  intro i
  induction i with
  | zero =>
    simpa [fullNewtonIter] using hθ₀
  | succ i ih =>
    let vi := fullNewtonIter W c A b μ v₀ i
    let hi := centeredDivergence hreg μ vi
    let di := newtonDir W c A b vi μ
    have hhi_nn : 0 ≤ hi := divergence_nonneg _ _
    have hθ_pow_le : θ ^ (2 ^ i) ≤ θ :=
      pow_le_of_le_one hθ_nn (by linarith) (pow_ne_zero i two_ne_zero)
    have hhi_half : hi ≤ 1 / 2 := ih.trans (hθ_pow_le.trans hθ_half)
    have hdi_bound : euclNorm di ^ 2 ≤ hi * (1 + euclNorm di) :=
      norm_newtonDir_sq_le hreg vi hμ
    have hdi_le_one : euclNorm di ≤ 1 := by
      have hsq_half : euclNorm di ^ 2 ≤ (1 / 2 : ℝ) * (1 + euclNorm di) := by
        nlinarith [euclNorm_nonneg di]
      nlinarith [euclNorm_nonneg di]
    have hdi_inf_le : ‖di‖ ^ 2 ≤ 1 := by
      have h1 := piNorm_sq_le_euclNorm_sq di
      nlinarith [euclNorm_nonneg di]
    have hα_one : dampedStepAlpha W c A b (1 / 2) μ vi = 1 := by
      simp only [dampedStepAlpha]
      exact max_eq_left (by nlinarith)
    have hfull := (lineDivergence_one_le_of_alpha_eq_one hreg (by norm_num) (by norm_num) hμ
      vi hα_one).1
    have hnext_eq : centeredDivergence hreg μ (fullNewtonIter W c A b μ v₀ (i + 1)) =
        lineDivergence hreg vi μ 1 := by
      simp [fullNewtonIter, lineDivergence, vi]
    rw [hnext_eq]
    have hquad : lineDivergence hreg vi μ 1 ≤ hi ^ 2 := by
      have h1 := piNorm_sq_le_euclNorm_sq di
      have hf0_eq : lineDivergence hreg vi μ 0 = hi := by simp [lineDivergence, hi]
      rw [hf0_eq] at hfull
      dsimp [hi, di] at hfull hdi_bound hdi_le_one hhi_nn h1
      have hdi_sq_le : euclNorm di ^ 2 ≤ hi * 2 := by nlinarith
      have hnorm_le : ‖di‖ ^ 2 ≤ hi * 2 := h1.trans hdi_sq_le
      nlinarith [sq_nonneg ‖di‖, sq_nonneg (euclNorm di)]
    calc
      lineDivergence hreg vi μ 1 ≤ hi ^ 2 := hquad
      _ ≤ (θ ^ (2 ^ i)) ^ 2 := pow_le_pow_left₀ hhi_nn ih 2
      _ = θ ^ (2 ^ (i + 1)) := by
        rw [← pow_mul, pow_succ]

end StepSizeAndConvergence

end Papers.arxiv_2212_02294
