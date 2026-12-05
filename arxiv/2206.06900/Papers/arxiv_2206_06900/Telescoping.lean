module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, Baoyu Zhou, Lin Xiao,
   "Grad-GradaGrad? A Non-Monotone Adaptive Stochastic Gradient Method", arXiv:2206.06900 (v1),
   https://arxiv.org/abs/2206.06900. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06900.WeightedMetrics
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Positivity

/-!
# Hypergradient Inequalities and Telescoped Regret Bounds

Formalizes the stochastic hypergradient lemmas, one-step momentum descent inequality, and
telescoped convergence bounds from Defazio, Zhou, and Xiao (*Grad-GradaGrad? A Non-Monotone
Adaptive Stochastic Gradient Method*, `arXiv:2206.06900v1`):

1. **Hypergradient conditional expectations** (`hyper_lemma`, `hypergrad_one_two`,
   `hyper_lemma_posDef`, `hypergrad_one_two_posDef`):
   conditional inner-product inequalities for `𝔼[⟨g_{k+1}, g_k⟩_{A_{k+1}⁻¹} | ℱ_{k+1}]` (Lemma 1)
   and `𝔼[⟨g_{k+1}, m_k⟩_{A_{k+1}⁻¹} | ℱ_{k+1}]` (Lemma 5) in both diagonal (`diagInner`) and
   general `Matrix.PosDef` (`Optimization.weightedInner`) metrics.
2. **One-step momentum descent & telescoped bounds** (`onestep_momentum_bound`,
   `telescoped_bound_projected`, `telescoped_bound_unconstrained`,
   `telescoped_bound_unconstrained_posDef`, `adagrad_key_bound_posDef`,
   `telescoped_bound_scalar_gradagrad`):
   one-step conditional descent (Lemma 6), base-step `k = 0` inequality, general `Matrix.PosDef`
   AdaGrad/GradaGrad unconstrained bounds (`Optimization.weightedNormSq`,
   `Optimization.weightedInner`), full projected & momentum telescoped bounds (Theorem 2
   and Appendix Section A.1), and direct instantiation for Algorithm 1 (`alg:gradagrad-scalar`).

Counterexamples on non-separable convex domains live in
`Papers.arxiv_2206_06900.NonseparableCounterexamples`.

## Main declarations

- `Papers.arxiv_2206_06900.hyper_lemma`,
  `Papers.arxiv_2206_06900.hypergrad_one_two`,
  `Papers.arxiv_2206_06900.hyper_lemma_posDef`,
  `Papers.arxiv_2206_06900.hypergrad_one_two_posDef`
- `Papers.arxiv_2206_06900.onestep_momentum_bound`,
  `Papers.arxiv_2206_06900.telescoped_bound_projected`,
  `Papers.arxiv_2206_06900.telescoped_bound_unconstrained`,
  `Papers.arxiv_2206_06900.telescoped_bound_unconstrained_posDef`,
  `Papers.arxiv_2206_06900.adagrad_key_bound_posDef`,
  `Papers.arxiv_2206_06900.telescoped_bound_scalar_gradagrad`

## Source correspondence

- AdaGrad key telescoping bound (`eq:adagrad-key-bound`, `adaptive2022.tex:260–264`) →
  `adagrad_key_bound_posDef` and `telescoped_bound_unconstrained_posDef` /
  `telescoped_bound_unconstrained` at `ρ = 0`.
- Lemma 1 (`lem:hyper-lemma`, `adaptive2022.tex:287–292`) → `hyper_lemma_posDef`, `hyper_lemma`.
- Theorem 2 (`thm:telescoped-bound`, `adaptive2022.tex:302–310`, `589–606`) →
  `telescoped_bound_unconstrained_posDef`, `telescoped_bound_scalar_gradagrad`,
  `telescoped_bound_projected`, `telescoped_bound_unconstrained`.
- Lemma 5 (`lem:hypergrad-1-2`, `adaptive2022.tex:541–546`) →
  `hypergrad_one_two_posDef`, `hypergrad_one_two`.
- Lemma 6 (`lem:onestep`, `adaptive2022.tex:556–565`) → `onestep_momentum_bound`.

## Formalization notes

- Standard unweighted Euclidean projection (`Optimization.metricProj X`) is nonexpansive in
  arbitrary positive diagonal norms when `X = Optimization.productSet Ω` is coordinatewise
  separable (`diagNormSq_metricProj_productSet_sub_le`), whereas on non-separable closed convex
  sets `X ⊆ ℝ²` both projection nonexpansiveness and Lemma 6 fail (see
  `Papers.arxiv_2206_06900.NonseparableCounterexamples`).
- Equation `eq:adagrad-key-bound` (`adagrad_key_bound_posDef`) holds for any reference point
  `xStar` without assuming `f xStar ≤ f (x k ω)`, since `ρ = 0`.
-/

@[expose] public section

open PaperLib
open MeasureTheory Filter Finset Set
open scoped InnerProductSpace BigOperators MeasureTheory ProbabilityTheory Matrix

namespace Papers.arxiv_2206_06900

/-! ### Hypergradient conditional expectation inequalities (Lemmas 1 and 5) -/

section Hypergradient

variable {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {μ : Measure Ω₀}
  {ℱ : Filtration ℕ mΩ} {d : ℕ}

private lemma condExp_diagInner_inv_le_sub
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {A_k : Ω₀ → Fin d → ℝ} {w x_prev x_curr g_k : Ω₀ → EuclideanSpace ℝ (Fin d)} (k : ℕ)
    (hx_prev : StronglyMeasurable[ℱ k] x_prev) (hx_curr : StronglyMeasurable[ℱ k] x_curr)
    (hstep : ∀ ω, x_prev ω - x_curr ω = diagMul (diagInv (A_k ω)) (w ω))
    (hg_int : Integrable g_k μ)
    (hinner_int : Integrable (fun ω ↦ diagInner (diagInv (A_k ω)) (g_k ω) (w ω)) μ)
    (hunbiased : ∀ᵐ ω ∂μ, μ[g_k | ℱ k] ω ∈ Optimization.hilbertSubdiff f (x_curr ω)) :
    μ[fun ω ↦ diagInner (diagInv (A_k ω)) (g_k ω) (w ω) | ℱ k] ≤ᵐ[μ]
      fun ω ↦ f (x_prev ω) - f (x_curr ω) := by
  have hrew : (fun ω ↦ diagInner (diagInv (A_k ω)) (g_k ω) (w ω)) =
      fun ω ↦ ⟪x_prev ω - x_curr ω, g_k ω⟫_ℝ := by
    ext ω
    rw [diagInner_inv_eq_inner_diagMul, ← hstep ω]
  have hinner_int' : Integrable (fun ω ↦ ⟪x_prev ω - x_curr ω, g_k ω⟫_ℝ) μ :=
    hrew ▸ hinner_int
  have hpull : μ[fun ω ↦ ⟪x_prev ω - x_curr ω, g_k ω⟫_ℝ | ℱ k] =ᵐ[μ]
      fun ω ↦ ⟪x_prev ω - x_curr ω, μ[g_k | ℱ k] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hx_prev.sub hx_curr) hinner_int' hg_int
  rw [hrew]
  filter_upwards [hpull, hunbiased] with ω hpullω hunbω
  rw [hpullω, real_inner_comm]
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hunbω (x_prev ω)
  linarith

/-- **Lemma 1 (`lem:hyper-lemma`)**: for any step `k + 1 ≥ 1`, `ℱ_{k+1}`-measurable iterates
`x_k, x_{k+1}` with `x_k - x_{k+1} = A_{k+1}⁻¹ g_k` and `ρ > 0`, an integrable conditionally
unbiased stochastic subgradient `g_{k+1}` (`μ[g_{k+1} | ℱ_{k+1}] ∈ ∂f(x_{k+1})` a.e.) satisfies
`0 ≤ -𝔼[ρ ⟨g_{k+1}, g_k⟩_{A_{k+1}⁻¹} | ℱ_{k+1}] + ρ (f(x_k) - f(x_{k+1}))` almost everywhere. -/
theorem hyper_lemma
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : ℕ → Ω₀ → Fin d → ℝ) (x g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ)
    (hx_prev : StronglyMeasurable[ℱ (k + 1)] (x k))
    (hx_curr : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)))
    (hstep : ∀ ω, x k ω - x (k + 1) ω = diagMul (diagInv (A (k + 1) ω)) (g k ω))
    (hg_int : Integrable (g (k + 1)) μ)
    (hinner_int :
      Integrable (fun ω ↦ diagInner (diagInv (A (k + 1) ω)) (g (k + 1) ω) (g k ω)) μ)
    (hunbiased :
      ∀ᵐ ω ∂μ, μ[g (k + 1) | ℱ (k + 1)] ω ∈ Optimization.hilbertSubdiff f (x (k + 1) ω)) :
    (0 : Ω₀ → ℝ) ≤ᵐ[μ] fun ω ↦
      -μ[fun ω' ↦ ρ * diagInner (diagInv (A (k + 1) ω')) (g (k + 1) ω') (g k ω') |
        ℱ (k + 1)] ω + ρ * (f (x k ω) - f (x (k + 1) ω)) := by
  have hle := condExp_diagInner_inv_le_sub (k + 1) hx_prev hx_curr hstep hg_int hinner_int
    hunbiased
  have hsm : μ[fun ω' ↦ ρ * diagInner (diagInv (A (k + 1) ω')) (g (k + 1) ω') (g k ω') |
      ℱ (k + 1)] =ᵐ[μ]
      ρ • μ[fun ω' ↦ diagInner (diagInv (A (k + 1) ω')) (g (k + 1) ω') (g k ω') |
        ℱ (k + 1)] := by
    rw [show (fun ω' ↦ ρ * diagInner (diagInv (A (k + 1) ω')) (g (k + 1) ω') (g k ω')) =
      ρ • fun ω' ↦ diagInner (diagInv (A (k + 1) ω')) (g (k + 1) ω') (g k ω') by
        ext; simp [smul_eq_mul]]
    exact condExp_smul ρ _ (ℱ (k + 1))
  filter_upwards [hle, hsm] with ω hleω hsmω
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hleω hsmω ⊢
  rw [hsmω]
  nlinarith

/-- **Lemma 5 (`lem:hypergrad-1-2`)**: for `k + 1 ≥ 1` with `x_{k+1} = x_k - A_{k+1}⁻¹ m_k` and
unbiased stochastic subgradient `𝔼[g_{k+1} | ℱ_{k+1}] ∈ ∂f(x_{k+1})`,
`𝔼[⟨g_{k+1}, m_k⟩_{A_{k+1}⁻¹} | ℱ_{k+1}] ≤ f(x_k) - f(x_{k+1})` almost surely. -/
theorem hypergrad_one_two
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : ℕ → Ω₀ → Fin d → ℝ) (x g m : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (k : ℕ)
    (hx_prev : StronglyMeasurable[ℱ (k + 1)] (x k))
    (hx_curr : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)))
    (hstep : ∀ ω, x k ω - x (k + 1) ω = diagMul (diagInv (A (k + 1) ω)) (m k ω))
    (hg_int : Integrable (g (k + 1)) μ)
    (hinner_int :
      Integrable (fun ω ↦ diagInner (diagInv (A (k + 1) ω)) (g (k + 1) ω) (m k ω)) μ)
    (hunbiased :
      ∀ᵐ ω ∂μ, μ[g (k + 1) | ℱ (k + 1)] ω ∈ Optimization.hilbertSubdiff f (x (k + 1) ω)) :
    μ[fun ω ↦ diagInner (diagInv (A (k + 1) ω)) (g (k + 1) ω) (m k ω) | ℱ (k + 1)] ≤ᵐ[μ]
      fun ω ↦ f (x k ω) - f (x (k + 1) ω) :=
  condExp_diagInner_inv_le_sub (k + 1) hx_prev hx_curr hstep hg_int hinner_int hunbiased

private lemma toEuclideanLin_mul_inv_cancel {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    B.toEuclideanLin (B⁻¹.toEuclideanLin v) = v := by
  rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.mul_nonsing_inv _ hB.det_pos.ne'.isUnit]
  ext i
  simp

private lemma toEuclideanLin_inv_mul_cancel {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    B⁻¹.toEuclideanLin (B.toEuclideanLin v) = v := by
  rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.nonsing_inv_mul _ hB.det_pos.ne'.isUnit]
  ext i
  simp

private lemma condExp_weightedInner_inv_le_sub
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {A_k : Ω₀ → Matrix (Fin d) (Fin d) ℝ}
    {w x_prev x_curr g_k : Ω₀ → EuclideanSpace ℝ (Fin d)} (k : ℕ)
    (hA_pd : ∀ ω, (A_k ω).PosDef)
    (hx_prev : StronglyMeasurable[ℱ k] x_prev) (hx_curr : StronglyMeasurable[ℱ k] x_curr)
    (hstep : ∀ ω, x_prev ω - x_curr ω = (A_k ω)⁻¹.toEuclideanLin (w ω))
    (hg_int : Integrable g_k μ)
    (hinner_int :
      Integrable (fun ω ↦ Optimization.weightedInner (A_k ω)⁻¹ (g_k ω) (w ω)) μ)
    (hunbiased : ∀ᵐ ω ∂μ, μ[g_k | ℱ k] ω ∈ Optimization.hilbertSubdiff f (x_curr ω)) :
    μ[fun ω ↦ Optimization.weightedInner (A_k ω)⁻¹ (g_k ω) (w ω) | ℱ k] ≤ᵐ[μ]
      fun ω ↦ f (x_prev ω) - f (x_curr ω) := by
  have hrew : (fun ω ↦ Optimization.weightedInner (A_k ω)⁻¹ (g_k ω) (w ω)) =
      fun ω ↦ ⟪x_prev ω - x_curr ω, g_k ω⟫_ℝ := by
    ext ω
    have hw : w ω = (A_k ω).toEuclideanLin (x_prev ω - x_curr ω) := by
      rw [hstep ω, toEuclideanLin_mul_inv_cancel (hA_pd ω)]
    rw [hw, Optimization.weightedInner_def, toEuclideanLin_inv_mul_cancel (hA_pd ω),
      real_inner_comm]
  have hinner_int' : Integrable (fun ω ↦ ⟪x_prev ω - x_curr ω, g_k ω⟫_ℝ) μ :=
    hrew ▸ hinner_int
  have hpull : μ[fun ω ↦ ⟪x_prev ω - x_curr ω, g_k ω⟫_ℝ | ℱ k] =ᵐ[μ]
      fun ω ↦ ⟪x_prev ω - x_curr ω, μ[g_k | ℱ k] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hx_prev.sub hx_curr) hinner_int' hg_int
  rw [hrew]
  filter_upwards [hpull, hunbiased] with ω hpullω hunbω
  rw [hpullω, real_inner_comm]
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp hunbω (x_prev ω)
  linarith

/-- **Lemma 1 (`lem:hyper-lemma`, general `Matrix.PosDef` metric)**: for any step `k + 1 ≥ 1`,
`ℱ_{k+1}`-measurable iterates `x_k, x_{k+1}` with `x_k - x_{k+1} = A_{k+1}⁻¹ g_k`,
`A_{k+1} ≻ 0`, and `ρ > 0`, an integrable conditionally unbiased stochastic subgradient `g_{k+1}`
satisfies `0 ≤ -𝔼[ρ ⟨g_{k+1}, g_k⟩_{A_{k+1}⁻¹} | ℱ_{k+1}] + ρ (f(x_k) - f(x_{k+1}))` a.e. -/
theorem hyper_lemma_posDef
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : ℕ → Ω₀ → Matrix (Fin d) (Fin d) ℝ)
    (x g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ)
    (hA_pd : ∀ ω, (A (k + 1) ω).PosDef)
    (hx_prev : StronglyMeasurable[ℱ (k + 1)] (x k))
    (hx_curr : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)))
    (hstep : ∀ ω, x k ω - x (k + 1) ω = (A (k + 1) ω)⁻¹.toEuclideanLin (g k ω))
    (hg_int : Integrable (g (k + 1)) μ)
    (hinner_int :
      Integrable (fun ω ↦ Optimization.weightedInner (A (k + 1) ω)⁻¹ (g (k + 1) ω) (g k ω)) μ)
    (hunbiased :
      ∀ᵐ ω ∂μ, μ[g (k + 1) | ℱ (k + 1)] ω ∈ Optimization.hilbertSubdiff f (x (k + 1) ω)) :
    (0 : Ω₀ → ℝ) ≤ᵐ[μ] fun ω ↦
      -μ[fun ω' ↦ ρ * Optimization.weightedInner (A (k + 1) ω')⁻¹ (g (k + 1) ω') (g k ω') |
        ℱ (k + 1)] ω + ρ * (f (x k ω) - f (x (k + 1) ω)) := by
  have hle := condExp_weightedInner_inv_le_sub (k + 1) hA_pd hx_prev hx_curr hstep hg_int
    hinner_int hunbiased
  have hsm : μ[fun ω' ↦ ρ * Optimization.weightedInner (A (k + 1) ω')⁻¹ (g (k + 1) ω') (g k ω') |
      ℱ (k + 1)] =ᵐ[μ]
      ρ • μ[fun ω' ↦ Optimization.weightedInner (A (k + 1) ω')⁻¹ (g (k + 1) ω') (g k ω') |
        ℱ (k + 1)] := by
    rw [show (fun ω' ↦ ρ * Optimization.weightedInner (A (k + 1) ω')⁻¹ (g (k + 1) ω') (g k ω')) =
      ρ • fun ω' ↦ Optimization.weightedInner (A (k + 1) ω')⁻¹ (g (k + 1) ω') (g k ω') by
        ext; simp [smul_eq_mul]]
    exact condExp_smul ρ _ (ℱ (k + 1))
  filter_upwards [hle, hsm] with ω hleω hsmω
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hleω hsmω ⊢
  rw [hsmω]
  nlinarith

/-- **Lemma 5 (`lem:hypergrad-1-2`, general `Matrix.PosDef` metric)**: for `k + 1 ≥ 1` with
`x_{k+1} = x_k - A_{k+1}⁻¹ m_k`, `A_{k+1} ≻ 0`, and unbiased stochastic subgradient
`𝔼[g_{k+1} | ℱ_{k+1}] ∈ ∂f(x_{k+1})`,
`𝔼[⟨g_{k+1}, m_k⟩_{A_{k+1}⁻¹} | ℱ_{k+1}] ≤ f(x_k) - f(x_{k+1})` almost surely. -/
theorem hypergrad_one_two_posDef
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : ℕ → Ω₀ → Matrix (Fin d) (Fin d) ℝ)
    (x g m : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (k : ℕ)
    (hA_pd : ∀ ω, (A (k + 1) ω).PosDef)
    (hx_prev : StronglyMeasurable[ℱ (k + 1)] (x k))
    (hx_curr : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)))
    (hstep : ∀ ω, x k ω - x (k + 1) ω = (A (k + 1) ω)⁻¹.toEuclideanLin (m k ω))
    (hg_int : Integrable (g (k + 1)) μ)
    (hinner_int :
      Integrable (fun ω ↦ Optimization.weightedInner (A (k + 1) ω)⁻¹ (g (k + 1) ω) (m k ω)) μ)
    (hunbiased :
      ∀ᵐ ω ∂μ, μ[g (k + 1) | ℱ (k + 1)] ω ∈ Optimization.hilbertSubdiff f (x (k + 1) ω)) :
    μ[fun ω ↦ Optimization.weightedInner (A (k + 1) ω)⁻¹ (g (k + 1) ω) (m k ω) | ℱ (k + 1)] ≤ᵐ[μ]
      fun ω ↦ f (x k ω) - f (x (k + 1) ω) :=
  condExp_weightedInner_inv_le_sub (k + 1) hA_pd hx_prev hx_curr hstep hg_int hinner_int hunbiased

end Hypergradient

/-! ### One-step momentum descent (Lemma 6) and telescoped bounds (Theorem 2 & Appendix A.1) -/

section TelescopingBounds

variable {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {d : ℕ}

private lemma onestep_momentum_pointwise
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {A_next : Fin d → ℝ} (hA_pos : ∀ i, 0 < A_next i)
    {z_curr g_curr xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ Optimization.productSet Ω) :
    diagNormSq A_next
        (Optimization.metricProj (Optimization.productSet Ω)
          (z_curr - diagMul (diagInv A_next) g_curr) - xStar) ≤
      diagNormSq A_next (z_curr - xStar) - 2 * ⟪g_curr, z_curr - xStar⟫_ℝ +
        diagNormSq (diagInv A_next) g_curr := by
  set step := diagMul (diagInv A_next) g_curr
  have hproj := diagNormSq_metricProj_productSet_sub_le hne hclosed hconv
    (fun i ↦ (hA_pos i).le) (z_curr - step) hxStar
  have hsub_eq : (z_curr - step) - xStar = (z_curr - xStar) - step := by abel
  have hexp := diagNormSq_sub A_next (z_curr - xStar) step
  have hcancel : diagInner A_next (z_curr - xStar) step = ⟪g_curr, z_curr - xStar⟫_ℝ := by
    rw [diagInner_comm, diagInner_diagMul_cancel (fun i ↦ (hA_pos i).ne')]
  have hsq : diagNormSq A_next step = diagNormSq (diagInv A_next) g_curr :=
    diagNormSq_diagMul_inv (fun i ↦ (hA_pos i).ne') g_curr
  rw [hsub_eq, hexp, hcancel, hsq] at hproj
  exact hproj

omit [IsProbabilityMeasure μ] in
/-- **Lemma 6 (`lem:onestep`, generalized to all `ρ ≥ 0`)**: on a coordinatewise separable closed
convex set `X = Optimization.productSet Ω` with `β ∈ [0, 1)` and `ρ ≥ 0`, for any step `k + 1 ≥ 1`,
`2 (f(x_{k+1}) - f(x_*)) ≤ 𝔼[‖z_{k+1} - x_*‖_{A_{k+2}}² - ‖z_{k+2} - x_*‖_{A_{k+2}}² | ℱ_{k+1}]
  - (2β / (1 - β) + ρ) (f(x_{k+1}) - f(x_*)) + (2β / (1 - β) + ρ) (f(x_k) - f(x_*))
  + 𝔼[‖g_{k+1}‖_{A_{k+2}⁻¹}² - ρ ⟨g_{k+1}, m_k⟩_{A_{k+1}⁻¹} | ℱ_{k+1}]` almost surely. -/
theorem onestep_momentum_bound
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : ℕ → Ω₀ → Fin d → ℝ) (z x g m : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    {β ρ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ : 0 ≤ ρ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ Optimization.productSet Ω)
    (k : ℕ)
    (hA_next_pos : ∀ ω i, 0 < A (k + 2) ω i)
    (hz_succ : ∀ ω, z (k + 2) ω = Optimization.metricProj (Optimization.productSet Ω)
      (z (k + 1) ω - diagMul (diagInv (A (k + 2) ω)) (g (k + 1) ω)))
    (hx_curr : ∀ ω, x (k + 1) ω = β • x k ω + (1 - β) • z (k + 1) ω)
    (hm_prev : ∀ ω, x k ω - x (k + 1) ω = diagMul (diagInv (A (k + 1) ω)) (m k ω))
    (hx_prev_meas : StronglyMeasurable[ℱ (k + 1)] (x k))
    (hx_curr_meas : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)))
    (hg_int : Integrable (g (k + 1)) μ)
    (hinner_z_int : Integrable (fun ω ↦ ⟪g (k + 1) ω, z (k + 1) ω - xStar⟫_ℝ) μ)
    (hinner_m_int :
      Integrable (fun ω ↦ diagInner (diagInv (A (k + 1) ω)) (g (k + 1) ω) (m k ω)) μ)
    (hnorm_z_curr_int :
      Integrable (fun ω ↦ diagNormSq (A (k + 2) ω) (z (k + 1) ω - xStar)) μ)
    (hnorm_z_succ_int :
      Integrable (fun ω ↦ diagNormSq (A (k + 2) ω) (z (k + 2) ω - xStar)) μ)
    (hnorm_g_int : Integrable (fun ω ↦ diagNormSq (diagInv (A (k + 2) ω)) (g (k + 1) ω)) μ)
    (hunbiased :
      ∀ᵐ ω ∂μ, μ[g (k + 1) | ℱ (k + 1)] ω ∈ Optimization.hilbertSubdiff f (x (k + 1) ω)) :
    (fun ω ↦ 2 * (f (x (k + 1) ω) - f xStar)) ≤ᵐ[μ] fun ω ↦
      μ[fun ω' ↦ diagNormSq (A (k + 2) ω') (z (k + 1) ω' - xStar) | ℱ (k + 1)] ω -
        μ[fun ω' ↦ diagNormSq (A (k + 2) ω') (z (k + 2) ω' - xStar) | ℱ (k + 1)] ω -
        (2 * β / (1 - β) + ρ) * (f (x (k + 1) ω) - f xStar) +
        (2 * β / (1 - β) + ρ) * (f (x k ω) - f xStar) +
        (μ[fun ω' ↦ diagNormSq (diagInv (A (k + 2) ω')) (g (k + 1) ω') | ℱ (k + 1)] ω -
          ρ * μ[fun ω' ↦ diagInner (diagInv (A (k + 1) ω')) (g (k + 1) ω') (m k ω') |
            ℱ (k + 1)] ω) := by
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hpt : (fun ω ↦ diagNormSq (A (k + 2) ω) (z (k + 2) ω - xStar)) ≤ᵐ[μ]
      fun ω ↦ diagNormSq (A (k + 2) ω) (z (k + 1) ω - xStar) -
        2 * ⟪g (k + 1) ω, z (k + 1) ω - xStar⟫_ℝ +
        diagNormSq (diagInv (A (k + 2) ω)) (g (k + 1) ω) := by
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only
    rw [hz_succ ω]
    exact onestep_momentum_pointwise hne hclosed hconv (hA_next_pos ω) hxStar
  have hint_sub : Integrable (fun ω ↦ diagNormSq (A (k + 2) ω) (z (k + 1) ω - xStar) -
      2 * ⟪g (k + 1) ω, z (k + 1) ω - xStar⟫_ℝ) μ :=
    hnorm_z_curr_int.sub (hinner_z_int.const_mul 2)
  have hint_rhs : Integrable (fun ω ↦ diagNormSq (A (k + 2) ω) (z (k + 1) ω - xStar) -
      2 * ⟪g (k + 1) ω, z (k + 1) ω - xStar⟫_ℝ +
      diagNormSq (diagInv (A (k + 2) ω)) (g (k + 1) ω)) μ :=
    hint_sub.add hnorm_g_int
  have hcond_mono := condExp_mono (m := ℱ (k + 1)) hnorm_z_succ_int hint_rhs hpt
  have hcond_split :
      μ[fun ω ↦ diagNormSq (A (k + 2) ω) (z (k + 1) ω - xStar) -
          2 * ⟪g (k + 1) ω, z (k + 1) ω - xStar⟫_ℝ +
          diagNormSq (diagInv (A (k + 2) ω)) (g (k + 1) ω) | ℱ (k + 1)] =ᵐ[μ]
        (μ[fun ω ↦ diagNormSq (A (k + 2) ω) (z (k + 1) ω - xStar) | ℱ (k + 1)] -
          (2 : ℝ) • μ[fun ω ↦ ⟪g (k + 1) ω, z (k + 1) ω - xStar⟫_ℝ | ℱ (k + 1)]) +
          μ[fun ω ↦ diagNormSq (diagInv (A (k + 2) ω)) (g (k + 1) ω) | ℱ (k + 1)] := by
    have h1 := condExp_add hint_sub hnorm_g_int (ℱ (k + 1))
    have h2 := condExp_sub hnorm_z_curr_int (hinner_z_int.const_mul 2) (ℱ (k + 1))
    have h3 : μ[fun ω ↦ 2 * ⟪g (k + 1) ω, z (k + 1) ω - xStar⟫_ℝ | ℱ (k + 1)] =ᵐ[μ]
        (2 : ℝ) • μ[fun ω ↦ ⟪g (k + 1) ω, z (k + 1) ω - xStar⟫_ℝ | ℱ (k + 1)] := by
      rw [show (fun ω ↦ 2 * ⟪g (k + 1) ω, z (k + 1) ω - xStar⟫_ℝ) =
        (2 : ℝ) • fun ω ↦ ⟪g (k + 1) ω, z (k + 1) ω - xStar⟫_ℝ by ext; simp [smul_eq_mul]]
      exact condExp_smul (2 : ℝ) _ (ℱ (k + 1))
    exact h1.trans ((h2.trans (EventuallyEq.rfl.sub h3)).add EventuallyEq.rfl)
  have hz_decomp : ∀ ω, z (k + 1) ω - xStar =
      (x (k + 1) ω - xStar) + (β / (1 - β)) • (x (k + 1) ω - x k ω) := by
    intro ω
    have hxk := hx_curr ω
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hxi : x (k + 1) ω i = β * x k ω i + (1 - β) * z (k + 1) ω i := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hxk
    field_simp [h1β_pos.ne']
    linarith
  have hz_meas : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ z (k + 1) ω - xStar) := by
    rw [show (fun ω ↦ z (k + 1) ω - xStar) =
      fun ω ↦ (x (k + 1) ω - xStar) + (β / (1 - β)) • (x (k + 1) ω - x k ω) from
        funext hz_decomp]
    exact (hx_curr_meas.sub stronglyMeasurable_const).add
      ((hx_curr_meas.sub hx_prev_meas).const_smul (β / (1 - β)))
  have hinner_rew : (fun ω ↦ ⟪g (k + 1) ω, z (k + 1) ω - xStar⟫_ℝ) =
      fun ω ↦ ⟪z (k + 1) ω - xStar, g (k + 1) ω⟫_ℝ := by
    ext ω; exact real_inner_comm _ _
  have hinner_int' : Integrable (fun ω ↦ ⟪z (k + 1) ω - xStar, g (k + 1) ω⟫_ℝ) μ := by
    simpa [hinner_rew] using hinner_z_int
  have hpull_z : μ[fun ω ↦ ⟪g (k + 1) ω, z (k + 1) ω - xStar⟫_ℝ | ℱ (k + 1)] =ᵐ[μ]
      fun ω ↦ ⟪μ[g (k + 1) | ℱ (k + 1)] ω, z (k + 1) ω - xStar⟫_ℝ := by
    rw [hinner_rew]
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hz_meas
      hinner_int' hg_int] with ω hω
    change μ[fun ω ↦ ⟪z (k + 1) ω - xStar, g (k + 1) ω⟫_ℝ | ℱ (k + 1)] ω =
      ⟪z (k + 1) ω - xStar, μ[g (k + 1) | ℱ (k + 1)] ω⟫_ℝ at hω
    rw [hω, real_inner_comm]
  have hhyper := condExp_diagInner_inv_le_sub (k + 1) hx_prev_meas hx_curr_meas hm_prev
    hg_int hinner_m_int hunbiased
  filter_upwards [hcond_mono, hcond_split, hpull_z, hunbiased, hhyper] with
    ω hmonoω hsplitω hpullω hunbω hhypω
  rw [hsplitω] at hmonoω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hmonoω hpullω hhypω ⊢
  have hsub1 := Optimization.mem_hilbertSubdiff_iff.mp hunbω xStar
  have hsub2 := Optimization.mem_hilbertSubdiff_iff.mp hunbω (x k ω)
  have hinner_id : ⟪μ[g (k + 1) | ℱ (k + 1)] ω, z (k + 1) ω - xStar⟫_ℝ =
      ⟪μ[g (k + 1) | ℱ (k + 1)] ω, x (k + 1) ω - xStar⟫_ℝ +
        (β / (1 - β)) * ⟪μ[g (k + 1) | ℱ (k + 1)] ω, x (k + 1) ω - x k ω⟫_ℝ := by
    rw [hz_decomp ω, inner_add_right, real_inner_smul_right]
  have hneg_inner : -⟪μ[g (k + 1) | ℱ (k + 1)] ω, z (k + 1) ω - xStar⟫_ℝ ≤
      (f xStar - f (x (k + 1) ω)) + (β / (1 - β)) * (f (x k ω) - f (x (k + 1) ω)) := by
    rw [hinner_id]
    have h1 : -⟪μ[g (k + 1) | ℱ (k + 1)] ω, x (k + 1) ω - xStar⟫_ℝ ≤
        f xStar - f (x (k + 1) ω) := by
      rw [← inner_neg_right, neg_sub]
      linarith
    have h2 : -⟪μ[g (k + 1) | ℱ (k + 1)] ω, x (k + 1) ω - x k ω⟫_ℝ ≤
        f (x k ω) - f (x (k + 1) ω) := by
      rw [← inner_neg_right, neg_sub]
      linarith
    have hβ_ratio : 0 ≤ β / (1 - β) := div_nonneg hβ0 h1β_pos.le
    nlinarith
  have hhyper_mul :
      0 ≤ ρ * (f (x k ω) - f (x (k + 1) ω)) -
        ρ * μ[fun ω' ↦ diagInner (diagInv (A (k + 1) ω')) (g (k + 1) ω') (m k ω') |
          ℱ (k + 1)] ω := by
    nlinarith
  have hcoeff1 : (2 * β / (1 - β) + ρ) * (f (x (k + 1) ω) - f xStar) =
      2 * ((β / (1 - β)) * (f (x (k + 1) ω) - f xStar)) + ρ * (f (x (k + 1) ω) - f xStar) := by
    ring
  have hcoeff2 : (2 * β / (1 - β) + ρ) * (f (x k ω) - f xStar) =
      2 * ((β / (1 - β)) * (f (x k ω) - f xStar)) + ρ * (f (x k ω) - f xStar) := by
    ring
  rw [hcoeff1, hcoeff2]
  linarith

private lemma base_step_expected_bound
    {ℱ : Filtration ℕ mΩ}
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : ℕ → Ω₀ → Fin d → ℝ) (z x g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ Optimization.productSet Ω)
    (hA1_pos : ∀ ω i, 0 < A 1 ω i)
    (hz1 : ∀ ω, z 1 ω = Optimization.metricProj (Optimization.productSet Ω)
      (z 0 ω - diagMul (diagInv (A 1 ω)) (g 0 ω)))
    (hz0_eq_x0 : ∀ ω, z 0 ω = x 0 ω)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hg0_int : Integrable (g 0) μ)
    (hinner_z0_int : Integrable (fun ω ↦ ⟪g 0 ω, z 0 ω - xStar⟫_ℝ) μ)
    (hnorm_z0_int : Integrable (fun ω ↦ diagNormSq (A 1 ω) (z 0 ω - xStar)) μ)
    (hnorm_z1_int : Integrable (fun ω ↦ diagNormSq (A 1 ω) (z 1 ω - xStar)) μ)
    (hnorm_g0_int : Integrable (fun ω ↦ diagNormSq (diagInv (A 1 ω)) (g 0 ω)) μ)
    (hunbiased0 : ∀ᵐ ω ∂μ, μ[g 0 | ℱ 0] ω ∈ Optimization.hilbertSubdiff f (x 0 ω))
    (hf0_int : Integrable (fun ω ↦ f (x 0 ω) - f xStar) μ) :
    2 * ∫ ω, (f (x 0 ω) - f xStar) ∂μ ≤
      ∫ ω, diagNormSq (A 1 ω) (z 0 ω - xStar) ∂μ -
        ∫ ω, diagNormSq (A 1 ω) (z 1 ω - xStar) ∂μ +
        ∫ ω, diagNormSq (diagInv (A 1 ω)) (g 0 ω) ∂μ := by
  have hpt : (fun ω ↦ diagNormSq (A 1 ω) (z 1 ω - xStar)) ≤ᵐ[μ]
      fun ω ↦ diagNormSq (A 1 ω) (z 0 ω - xStar) - 2 * ⟪g 0 ω, z 0 ω - xStar⟫_ℝ +
        diagNormSq (diagInv (A 1 ω)) (g 0 ω) := by
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only
    rw [hz1 ω]
    exact onestep_momentum_pointwise hne hclosed hconv (hA1_pos ω) hxStar
  have hint_z : ∫ ω, diagNormSq (A 1 ω) (z 1 ω - xStar) ∂μ ≤
      ∫ ω, diagNormSq (A 1 ω) (z 0 ω - xStar) ∂μ -
        2 * ∫ ω, ⟪g 0 ω, z 0 ω - xStar⟫_ℝ ∂μ +
        ∫ ω, diagNormSq (diagInv (A 1 ω)) (g 0 ω) ∂μ := by
    have hint_sub : Integrable (fun ω ↦ diagNormSq (A 1 ω) (z 0 ω - xStar) -
        2 * ⟪g 0 ω, z 0 ω - xStar⟫_ℝ) μ :=
      hnorm_z0_int.sub (hinner_z0_int.const_mul 2)
    have hint_rhs : Integrable (fun ω ↦ diagNormSq (A 1 ω) (z 0 ω - xStar) -
        2 * ⟪g 0 ω, z 0 ω - xStar⟫_ℝ + diagNormSq (diagInv (A 1 ω)) (g 0 ω)) μ :=
      hint_sub.add hnorm_g0_int
    have hmono := integral_mono_ae hnorm_z1_int hint_rhs hpt
    rw [integral_add hint_sub hnorm_g0_int,
      integral_sub hnorm_z0_int (hinner_z0_int.const_mul 2), integral_const_mul] at hmono
    exact hmono
  have hz0_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ z 0 ω - xStar) := by
    rw [show (fun ω ↦ z 0 ω - xStar) = fun ω ↦ x 0 ω - xStar from
      funext fun ω ↦ by rw [hz0_eq_x0]]
    exact hx0_meas.sub stronglyMeasurable_const
  have hinner_rew : (fun ω ↦ ⟪g 0 ω, z 0 ω - xStar⟫_ℝ) =
      fun ω ↦ ⟪z 0 ω - xStar, g 0 ω⟫_ℝ := by
    ext ω; exact real_inner_comm _ _
  have hinner_int' : Integrable (fun ω ↦ ⟪z 0 ω - xStar, g 0 ω⟫_ℝ) μ := by
    simpa [hinner_rew] using hinner_z0_int
  have hpull : μ[fun ω ↦ ⟪g 0 ω, z 0 ω - xStar⟫_ℝ | ℱ 0] =ᵐ[μ]
      fun ω ↦ ⟪μ[g 0 | ℱ 0] ω, z 0 ω - xStar⟫_ℝ := by
    rw [hinner_rew]
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hz0_meas
      hinner_int' hg0_int] with ω hω
    change μ[fun ω ↦ ⟪z 0 ω - xStar, g 0 ω⟫_ℝ | ℱ 0] ω = ⟪z 0 ω - xStar, μ[g 0 | ℱ 0] ω⟫_ℝ at hω
    rw [hω, real_inner_comm]
  have hsub_ae : (fun ω ↦ f (x 0 ω) - f xStar) ≤ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ ⟪g 0 ω', z 0 ω' - xStar⟫_ℝ | ℱ 0] ω := by
    filter_upwards [hpull, hunbiased0] with ω hpullω hunbω
    rw [hpullω, hz0_eq_x0 ω]
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hunbω xStar
    have hneg : -⟪μ[g 0 | ℱ 0] ω, x 0 ω - xStar⟫_ℝ = ⟪μ[g 0 | ℱ 0] ω, xStar - x 0 ω⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hf_le : ∫ ω, (f (x 0 ω) - f xStar) ∂μ ≤ ∫ ω, ⟪g 0 ω, z 0 ω - xStar⟫_ℝ ∂μ := by
    have h1 := integral_mono_ae hf0_int integrable_condExp hsub_ae
    rw [integral_condExp (ℱ.le 0)] at h1
    exact h1
  linarith

private lemma sum_range_eq_zero_add_Icc (m : ℕ) (φ : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 1), φ k = φ 0 + ∑ k ∈ Finset.Icc 1 m, φ k := by
  induction m with
  | zero => simp
  | succ j ih =>
    have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp)]
    ring

omit [IsProbabilityMeasure μ] in
private lemma sum_diagNormSq_telescoping
    (A : ℕ → Ω₀ → Fin d → ℝ) (z : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hA_pos : ∀ k ω i, 0 < A k ω i)
    (hnorm_z_next_int : ∀ k ≤ n,
      Integrable (fun ω ↦ diagNormSq (A (k + 1) ω) (z k ω - xStar)) μ)
    (hnorm_z_curr_int : ∀ k ≤ n + 1,
      Integrable (fun ω ↦ diagNormSq (A k ω) (z k ω - xStar)) μ) :
    (∫ ω, diagNormSq (A 1 ω) (z 0 ω - xStar) ∂μ -
      ∫ ω, diagNormSq (A 1 ω) (z 1 ω - xStar) ∂μ) +
      (∑ k ∈ Finset.Icc 1 n,
        ∫ ω, diagNormSq (A (k + 1) ω) (z k ω - xStar) ∂μ -
        ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, diagNormSq (A (k + 1) ω) (z (k + 1) ω - xStar) ∂μ) ≤
      ∫ ω, diagNormSq (A 1 ω) (z 0 ω - xStar) ∂μ +
        ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar) ∂μ := by
  have hrew_diff : ∀ k ∈ Finset.Icc 1 n,
      ∫ ω, diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar) ∂μ =
        ∫ ω, diagNormSq (A (k + 1) ω) (z k ω - xStar) ∂μ -
          ∫ ω, diagNormSq (A k ω) (z k ω - xStar) ∂μ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have heq : (fun ω ↦ diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar)) =
        fun ω ↦ diagNormSq (A (k + 1) ω) (z k ω - xStar) -
          diagNormSq (A k ω) (z k ω - xStar) := by
      ext ω; exact diagNormSq_sub_weights (A k ω) (A (k + 1) ω) (z k ω - xStar)
    rw [heq, integral_sub (hnorm_z_next_int k hk.2)
      (hnorm_z_curr_int k (Nat.le_trans hk.2 (Nat.le_succ n)))]
  rw [Finset.sum_congr rfl hrew_diff]
  have hteles : ∀ m : ℕ,
      (∫ ω, diagNormSq (A 1 ω) (z 0 ω - xStar) ∂μ -
        ∫ ω, diagNormSq (A 1 ω) (z 1 ω - xStar) ∂μ) +
        ∑ k ∈ Finset.Icc 1 m,
          (∫ ω, diagNormSq (A (k + 1) ω) (z k ω - xStar) ∂μ -
            ∫ ω, diagNormSq (A (k + 1) ω) (z (k + 1) ω - xStar) ∂μ) =
        ∫ ω, diagNormSq (A 1 ω) (z 0 ω - xStar) ∂μ +
          ∑ k ∈ Finset.Icc 1 m,
            (∫ ω, diagNormSq (A (k + 1) ω) (z k ω - xStar) ∂μ -
              ∫ ω, diagNormSq (A k ω) (z k ω - xStar) ∂μ) -
          ∫ ω, diagNormSq (A (m + 1) ω) (z (m + 1) ω - xStar) ∂μ := by
    intro m
    induction m with
    | zero => simp
    | succ j ihj =>
      have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      linarith
  rw [← Finset.sum_sub_distrib, hteles n]
  have hlast_nn : 0 ≤ ∫ ω, diagNormSq (A (n + 1) ω) (z (n + 1) ω - xStar) ∂μ :=
    integral_nonneg fun ω ↦ diagNormSq_nonneg (fun i ↦ (hA_pos (n + 1) ω i).le) _
  linarith

private lemma sum_suboptimality_telescoping (a : ℕ → ℝ) (C : ℝ)
    (n : ℕ) (hC_an : 0 ≤ C * a n) :
    -(C * ∑ k ∈ Finset.Icc 1 n, a k) + C * ∑ k ∈ Finset.Icc 1 n, a (k - 1) ≤ C * a 0 := by
  have hteles_f : ∀ m : ℕ,
      ∑ k ∈ Finset.Icc 1 m, (-C * a k + C * a (k - 1)) = C * a 0 - C * a m := by
    intro m
    induction m with
    | zero => simp
    | succ j ihj =>
      have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ihj]
      simp only [Nat.add_sub_cancel]
      ring
  have hsplit_f :
      ∑ k ∈ Finset.Icc 1 n, (-C * a k + C * a (k - 1)) =
        -(C * ∑ k ∈ Finset.Icc 1 n, a k) + C * ∑ k ∈ Finset.Icc 1 n, a (k - 1) := by
    simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [← hsplit_f, hteles_f n]
  linarith

private lemma integral_onestep_momentum_bound
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ℕ → Ω₀ → Fin d → ℝ) (z x g m : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    {β ρ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ : 0 ≤ ρ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ Optimization.productSet Ω)
    (j : ℕ)
    (hA_next_pos : ∀ ω i, 0 < A (j + 2) ω i)
    (hz_succ : ∀ ω, z (j + 2) ω = Optimization.metricProj (Optimization.productSet Ω)
      (z (j + 1) ω - diagMul (diagInv (A (j + 2) ω)) (g (j + 1) ω)))
    (hx_curr : ∀ ω, x (j + 1) ω = β • x j ω + (1 - β) • z (j + 1) ω)
    (hm_prev : ∀ ω, x j ω - x (j + 1) ω = diagMul (diagInv (A (j + 1) ω)) (m j ω))
    (hx_prev_meas : StronglyMeasurable[ℱ (j + 1)] (x j))
    (hx_curr_meas : StronglyMeasurable[ℱ (j + 1)] (x (j + 1)))
    (hg_int : Integrable (g (j + 1)) μ)
    (hinner_z_int : Integrable (fun ω ↦ ⟪g (j + 1) ω, z (j + 1) ω - xStar⟫_ℝ) μ)
    (hinner_m_int :
      Integrable (fun ω ↦ diagInner (diagInv (A (j + 1) ω)) (g (j + 1) ω) (m j ω)) μ)
    (hnorm_z_curr_int :
      Integrable (fun ω ↦ diagNormSq (A (j + 2) ω) (z (j + 1) ω - xStar)) μ)
    (hnorm_z_succ_int :
      Integrable (fun ω ↦ diagNormSq (A (j + 2) ω) (z (j + 2) ω - xStar)) μ)
    (hnorm_g_int : Integrable (fun ω ↦ diagNormSq (diagInv (A (j + 2) ω)) (g (j + 1) ω)) μ)
    (hf_prev_int : Integrable (fun ω ↦ f (x j ω) - f xStar) μ)
    (hf_curr_int : Integrable (fun ω ↦ f (x (j + 1) ω) - f xStar) μ)
    (hunbiased :
      ∀ᵐ ω ∂μ, μ[g (j + 1) | ℱ (j + 1)] ω ∈ Optimization.hilbertSubdiff f (x (j + 1) ω)) :
    2 * ∫ ω, (f (x (j + 1) ω) - f xStar) ∂μ ≤
      (∫ ω, diagNormSq (A (j + 2) ω) (z (j + 1) ω - xStar) ∂μ -
        ∫ ω, diagNormSq (A (j + 2) ω) (z (j + 2) ω - xStar) ∂μ) -
      (2 * β / (1 - β) + ρ) * ∫ ω, (f (x (j + 1) ω) - f xStar) ∂μ +
      (2 * β / (1 - β) + ρ) * ∫ ω, (f (x j ω) - f xStar) ∂μ +
      (∫ ω, diagNormSq (diagInv (A (j + 2) ω)) (g (j + 1) ω) ∂μ -
        ρ * ∫ ω, diagInner (diagInv (A (j + 1) ω)) (g (j + 1) ω) (m j ω) ∂μ) := by
  set C := 2 * β / (1 - β) + ρ
  have hae := onestep_momentum_bound hne hclosed hconv A z x g m hβ0 hβ1 hρ hxStar j
    hA_next_pos hz_succ hx_curr hm_prev hx_prev_meas hx_curr_meas hg_int hinner_z_int
    hinner_m_int hnorm_z_curr_int hnorm_z_succ_int hnorm_g_int hunbiased
  have hint1 : Integrable (fun ω ↦
      μ[fun ω' ↦ diagNormSq (A (j + 2) ω') (z (j + 1) ω' - xStar) | ℱ (j + 1)] ω -
        μ[fun ω' ↦ diagNormSq (A (j + 2) ω') (z (j + 2) ω' - xStar) | ℱ (j + 1)] ω) μ :=
    integrable_condExp.sub integrable_condExp
  have hint2 : Integrable (fun ω ↦
      (μ[fun ω' ↦ diagNormSq (A (j + 2) ω') (z (j + 1) ω' - xStar) | ℱ (j + 1)] ω -
        μ[fun ω' ↦ diagNormSq (A (j + 2) ω') (z (j + 2) ω' - xStar) | ℱ (j + 1)] ω) -
        C * (f (x (j + 1) ω) - f xStar)) μ :=
    hint1.sub (hf_curr_int.const_mul C)
  have hint3 : Integrable (fun ω ↦
      (μ[fun ω' ↦ diagNormSq (A (j + 2) ω') (z (j + 1) ω' - xStar) | ℱ (j + 1)] ω -
        μ[fun ω' ↦ diagNormSq (A (j + 2) ω') (z (j + 2) ω' - xStar) | ℱ (j + 1)] ω -
        C * (f (x (j + 1) ω) - f xStar)) +
        C * (f (x j ω) - f xStar)) μ :=
    hint2.add (hf_prev_int.const_mul C)
  have hint4 : Integrable (fun ω ↦
      μ[fun ω' ↦ diagNormSq (diagInv (A (j + 2) ω')) (g (j + 1) ω') | ℱ (j + 1)] ω -
        ρ * μ[fun ω' ↦ diagInner (diagInv (A (j + 1) ω')) (g (j + 1) ω') (m j ω') |
          ℱ (j + 1)] ω) μ :=
    integrable_condExp.sub (integrable_condExp.const_mul ρ)
  have hmono := integral_mono_ae (hf_curr_int.const_mul 2) (hint3.add hint4) hae
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add hint3 hint4,
    integral_add hint2 (hf_prev_int.const_mul C),
    integral_sub hint1 (hf_curr_int.const_mul C),
    integral_sub integrable_condExp integrable_condExp,
    integral_sub integrable_condExp (integrable_condExp.const_mul ρ),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_condExp (ℱ.le (j + 1)), integral_condExp (ℱ.le (j + 1)),
    integral_condExp (ℱ.le (j + 1)), integral_condExp (ℱ.le (j + 1))] at hmono
  exact hmono

/-- **Theorem 2 (`thm:telescoped-bound`, full projected & momentum form from Appendix A.1)**:
on a coordinatewise separable closed convex set `X = Optimization.productSet Ω` with `β ∈ [0, 1)`,
`ρ ≥ 0`, and horizon `n : ℕ`,
`2 ∑_{k=0}^n 𝔼[f(x_k) - f_*] ≤ 𝔼[‖z_0 - x_*‖_{A_1}²]
  + (2β / (1 - β) + ρ) 𝔼[f(x_0) - f_*]
  + ∑_{k=1}^n 𝔼[‖z_k - x_*‖_{A_{k+1} - A_k}²]
  + ∑_{k=0}^n 𝔼[‖g_k‖_{A_{k+1}⁻¹}² - ρ ⟨g_k, m_{k-1}⟩_{A_k⁻¹}]`
(with `m_{-1} = 0` and `A_0 > 0`). -/
theorem telescoped_bound_projected
    {Ω : Fin d → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : ℕ → Ω₀ → Fin d → ℝ) (z x g m : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    {β ρ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ : 0 ≤ ρ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ Optimization.productSet Ω)
    (n : ℕ)
    (hA_pos : ∀ k ω i, 0 < A k ω i)
    (hz_succ : ∀ k ω, z (k + 1) ω = Optimization.metricProj (Optimization.productSet Ω)
      (z k ω - diagMul (diagInv (A (k + 1) ω)) (g k ω)))
    (hz0_eq_x0 : ∀ ω, z 0 ω = x 0 ω)
    (hx_succ : ∀ k ω, x (k + 1) ω = β • x k ω + (1 - β) • z (k + 1) ω)
    (hm_zero : ∀ ω, m 0 ω = 0)
    (hm_succ : ∀ k ω, x k ω - x (k + 1) ω = diagMul (diagInv (A (k + 1) ω)) (m (k + 1) ω))
    (hx_meas : ∀ k ≤ n, StronglyMeasurable[ℱ k] (x k))
    (hg_int : ∀ k ≤ n, Integrable (g k) μ)
    (hinner_z_int : ∀ k ≤ n, Integrable (fun ω ↦ ⟪g k ω, z k ω - xStar⟫_ℝ) μ)
    (hinner_m_int : ∀ k ≤ n,
      Integrable (fun ω ↦ diagInner (diagInv (A k ω)) (g k ω) (m k ω)) μ)
    (hnorm_z_next_int : ∀ k ≤ n,
      Integrable (fun ω ↦ diagNormSq (A (k + 1) ω) (z k ω - xStar)) μ)
    (hnorm_z_curr_int : ∀ k ≤ n + 1,
      Integrable (fun ω ↦ diagNormSq (A k ω) (z k ω - xStar)) μ)
    (hnorm_g_int : ∀ k ≤ n,
      Integrable (fun ω ↦ diagNormSq (diagInv (A (k + 1) ω)) (g k ω)) μ)
    (hf_int : ∀ k ≤ n, Integrable (fun ω ↦ f (x k ω) - f xStar) μ)
    (hf_min : ∀ k ≤ n, ∀ ω, f xStar ≤ f (x k ω))
    (hunbiased : ∀ k ≤ n, ∀ᵐ ω ∂μ, μ[g k | ℱ k] ω ∈ Optimization.hilbertSubdiff f (x k ω)) :
    2 * ∑ k ∈ Finset.range (n + 1), ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      ∫ ω, diagNormSq (A 1 ω) (z 0 ω - xStar) ∂μ +
        (2 * β / (1 - β) + ρ) * ∫ ω, (f (x 0 ω) - f xStar) ∂μ +
        ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (z k ω - xStar) ∂μ +
        ∑ k ∈ Finset.range (n + 1),
          ∫ ω, (diagNormSq (diagInv (A (k + 1) ω)) (g k ω) -
            ρ * diagInner (diagInv (A k ω)) (g k ω) (m k ω)) ∂μ := by
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  set C := 2 * β / (1 - β) + ρ
  have hC_nn : 0 ≤ C := by positivity
  have hstep_k : ∀ k ∈ Finset.Icc 1 n,
      2 * ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
        (∫ ω, diagNormSq (A (k + 1) ω) (z k ω - xStar) ∂μ -
          ∫ ω, diagNormSq (A (k + 1) ω) (z (k + 1) ω - xStar) ∂μ) -
        C * ∫ ω, (f (x k ω) - f xStar) ∂μ +
        C * ∫ ω, (f (x (k - 1) ω) - f xStar) ∂μ +
        (∫ ω, diagNormSq (diagInv (A (k + 1) ω)) (g k ω) ∂μ -
          ρ * ∫ ω, diagInner (diagInv (A k ω)) (g k ω) (m k ω) ∂μ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk.1)
    rw [Nat.succ_eq_add_one]
    simp only [Nat.add_sub_cancel]
    exact integral_onestep_momentum_bound hne hclosed hconv f A z x g (fun t ω ↦ m (t + 1) ω)
      hβ0 hβ1 hρ hxStar j (fun ω i ↦ hA_pos (j + 2) ω i) (hz_succ (j + 1)) (hx_succ j)
      (hm_succ j) ((hx_meas j (Nat.le_trans (Nat.le_succ j) hk.2)).mono (ℱ.mono (Nat.le_succ j)))
      (hx_meas (j + 1) hk.2) (hg_int (j + 1) hk.2) (hinner_z_int (j + 1) hk.2)
      (hinner_m_int (j + 1) hk.2) (hnorm_z_next_int (j + 1) hk.2)
      (hnorm_z_curr_int (j + 2) (Nat.add_le_add_right hk.2 1)) (hnorm_g_int (j + 1) hk.2)
      (hf_int j (Nat.le_trans (Nat.le_succ j) hk.2)) (hf_int (j + 1) hk.2)
      (hunbiased (j + 1) hk.2)
  have hbase := base_step_expected_bound hne hclosed hconv A z x g hxStar
    (fun ω i ↦ hA_pos 1 ω i) (hz_succ 0) hz0_eq_x0 (hx_meas 0 (Nat.zero_le n))
    (hg_int 0 (Nat.zero_le n)) (hinner_z_int 0 (Nat.zero_le n))
    (hnorm_z_next_int 0 (Nat.zero_le n)) (hnorm_z_curr_int 1 (Nat.le_add_left 1 n))
    (hnorm_g_int 0 (Nat.zero_le n)) (hunbiased 0 (Nat.zero_le n)) (hf_int 0 (Nat.zero_le n))
  have hz_tele := sum_diagNormSq_telescoping A z xStar n hA_pos hnorm_z_next_int hnorm_z_curr_int
  have hf_tele := sum_suboptimality_telescoping (fun k ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) C n
    (mul_nonneg hC_nn (integral_nonneg fun ω ↦ sub_nonneg.mpr (hf_min n le_rfl ω)))
  have hg_sum_rew :
      ∫ ω, diagNormSq (diagInv (A 1 ω)) (g 0 ω) ∂μ +
        (∑ k ∈ Finset.Icc 1 n, ∫ ω, diagNormSq (diagInv (A (k + 1) ω)) (g k ω) ∂μ -
          ρ * ∑ k ∈ Finset.Icc 1 n, ∫ ω, diagInner (diagInv (A k ω)) (g k ω) (m k ω) ∂μ) =
        ∑ k ∈ Finset.range (n + 1),
          ∫ ω, (diagNormSq (diagInv (A (k + 1) ω)) (g k ω) -
            ρ * diagInner (diagInv (A k ω)) (g k ω) (m k ω)) ∂μ := by
    rw [sum_range_eq_zero_add_Icc n]
    have h0 : ∫ ω, (diagNormSq (diagInv (A 1 ω)) (g 0 ω) -
        ρ * diagInner (diagInv (A 0 ω)) (g 0 ω) (m 0 ω)) ∂μ =
        ∫ ω, diagNormSq (diagInv (A 1 ω)) (g 0 ω) ∂μ := by
      simp [hm_zero]
    have hk_eq : ∀ k ∈ Finset.Icc 1 n,
        ∫ ω, (diagNormSq (diagInv (A (k + 1) ω)) (g k ω) -
          ρ * diagInner (diagInv (A k ω)) (g k ω) (m k ω)) ∂μ =
          ∫ ω, diagNormSq (diagInv (A (k + 1) ω)) (g k ω) ∂μ -
            ρ * ∫ ω, diagInner (diagInv (A k ω)) (g k ω) (m k ω) ∂μ := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [integral_sub (hnorm_g_int k hk.2) ((hinner_m_int k hk.2).const_mul ρ),
        integral_const_mul]
    rw [h0, Finset.sum_congr rfl hk_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_range_eq_zero_add_Icc n (fun k ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ), mul_add]
  have hsum_step := Finset.sum_le_sum hstep_k
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_step
  rw [← hg_sum_rew]
  linarith

private lemma prevGrad_eval {E : Type*} [Zero E] (g : ℕ → Ω₀ → E) (k : ℕ) (ω : Ω₀) :
    prevGrad (fun t ↦ g t ω) k = prevGrad (fun t ↦ g t) k ω := by
  cases k <;> rfl

/-- **Theorem 2 (`thm:telescoped-bound`, unconstrained `X = Set.univ`, `β = 0` specialization)**:
the exact unconstrained, momentum-free telescoped expected bound from Section 2. -/
theorem telescoped_bound_unconstrained
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : ℕ → Ω₀ → Fin d → ℝ) (x g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hA_pos : ∀ k ω i, 0 < A k ω i)
    (hx_succ : ∀ k ω, x (k + 1) ω = x k ω - diagMul (diagInv (A (k + 1) ω)) (g k ω))
    (hx_meas : ∀ k ≤ n, StronglyMeasurable[ℱ k] (x k))
    (hg_int : ∀ k ≤ n, Integrable (g k) μ)
    (hinner_x_int : ∀ k ≤ n, Integrable (fun ω ↦ ⟪g k ω, x k ω - xStar⟫_ℝ) μ)
    (hinner_g_int : ∀ k ∈ Finset.Icc 1 n,
      Integrable (fun ω ↦ diagInner (diagInv (A k ω)) (g k ω) (g (k - 1) ω)) μ)
    (hnorm_x_next_int : ∀ k ≤ n,
      Integrable (fun ω ↦ diagNormSq (A (k + 1) ω) (x k ω - xStar)) μ)
    (hnorm_x_curr_int : ∀ k ≤ n + 1,
      Integrable (fun ω ↦ diagNormSq (A k ω) (x k ω - xStar)) μ)
    (hnorm_g_int : ∀ k ≤ n,
      Integrable (fun ω ↦ diagNormSq (diagInv (A (k + 1) ω)) (g k ω)) μ)
    (hf_int : ∀ k ≤ n, Integrable (fun ω ↦ f (x k ω) - f xStar) μ)
    (hf_min : ∀ k ≤ n, ∀ ω, f xStar ≤ f (x k ω))
    (hunbiased : ∀ k ≤ n, ∀ᵐ ω ∂μ, μ[g k | ℱ k] ω ∈ Optimization.hilbertSubdiff f (x k ω)) :
    2 * ∑ k ∈ Finset.range (n + 1), ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      ∫ ω, diagNormSq (A 1 ω) (x 0 ω - xStar) ∂μ +
        ρ * ∫ ω, (f (x 0 ω) - f xStar) ∂μ +
        ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, diagNormSq (fun i ↦ A (k + 1) ω i - A k ω i) (x k ω - xStar) ∂μ +
        ∑ k ∈ Finset.range (n + 1),
          ∫ ω, (diagNormSq (diagInv (A (k + 1) ω)) (g k ω) -
            ρ * diagInner (diagInv (A k ω)) (g k ω) (prevGrad (fun k ↦ g k) k ω)) ∂μ := by
  let Ω : Fin d → Set ℝ := fun _ ↦ Set.univ
  have hne : ∀ i, (Ω i).Nonempty := fun _ ↦ ⟨0, Set.mem_univ _⟩
  have hclosed : ∀ i, IsClosed (Ω i) := fun _ ↦ isClosed_univ
  have hconv : ∀ i, Convex ℝ (Ω i) := fun _ ↦ convex_univ
  have hxStar : xStar ∈ Optimization.productSet Ω := fun _ ↦ Set.mem_univ _
  have hproj_univ : Optimization.productSet Ω = (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
    ext v; simp [Ω]
  let m : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d) := fun k ω ↦ prevGrad (fun t ↦ g t ω) k
  have hm_zero : ∀ ω, m 0 ω = 0 := fun _ ↦ rfl
  have hm_succ : ∀ k ω, x k ω - x (k + 1) ω = diagMul (diagInv (A (k + 1) ω)) (m (k + 1) ω) := by
    intro k ω
    rw [hx_succ k ω]
    simp [m]
  have hinner_m_int : ∀ k ≤ n,
      Integrable (fun ω ↦ diagInner (diagInv (A k ω)) (g k ω) (m k ω)) μ := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [m]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      exact hinner_g_int (j + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hk⟩)
  have hmain := telescoped_bound_projected hne hclosed hconv A x x g m
    le_rfl zero_lt_one hρ hxStar n hA_pos
    (fun k ω ↦ by
      rw [hproj_univ, Optimization.metricProj_eq_self (Set.mem_univ _), hx_succ k ω])
    (fun _ ↦ rfl)
    (fun k ω ↦ by simp [hx_succ k ω])
    hm_zero hm_succ hx_meas hg_int hinner_x_int hinner_m_int
    hnorm_x_next_int hnorm_x_curr_int hnorm_g_int hf_int hf_min hunbiased
  simpa only [m, prevGrad_eval, mul_zero, zero_div, sub_zero, zero_add] using hmain

private lemma unconstrained_step_identity_posDef
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (x_curr x_next g_curr xStar : EuclideanSpace ℝ (Fin d))
    (hstep : x_next = x_curr - B⁻¹.toEuclideanLin g_curr) :
    Optimization.weightedNormSq B (x_next - xStar) =
      Optimization.weightedNormSq B (x_curr - xStar) - 2 * ⟪g_curr, x_curr - xStar⟫_ℝ +
        Optimization.weightedNormSq B⁻¹ g_curr := by
  have hsub_eq : x_next - xStar = (x_curr - xStar) - B⁻¹.toEuclideanLin g_curr := by
    rw [hstep]; abel
  have hSym : Bᵀ = B := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  rw [hsub_eq, Optimization.weightedNormSq_sub_eq hSym,
    Optimization.weightedInner_inv_cancel_right hB.det_pos.ne'.isUnit,
    Optimization.weightedNormSq_inv_mulVec hB.det_pos.ne'.isUnit hSym,
    ← Optimization.weightedNormSq_def, real_inner_comm (x_curr - xStar) g_curr]

private lemma unconstrained_onestep_expected_posDef
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : ℕ → Ω₀ → Matrix (Fin d) (Fin d) ℝ)
    (x g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hA_next_pd : ∀ ω, (A (k + 1) ω).PosDef)
    (hx_succ : ∀ ω, x (k + 1) ω = x k ω - (A (k + 1) ω)⁻¹.toEuclideanLin (g k ω))
    (hx_meas : StronglyMeasurable[ℱ k] (x k))
    (hg_int : Integrable (g k) μ)
    (hinner_x_int : Integrable (fun ω ↦ ⟪g k ω, x k ω - xStar⟫_ℝ) μ)
    (hnorm_x_curr_int :
      Integrable (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar)) μ)
    (hnorm_g_int :
      Integrable (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω)) μ)
    (hf_int : Integrable (fun ω ↦ f (x k ω) - f xStar) μ)
    (hunbiased : ∀ᵐ ω ∂μ, μ[g k | ℱ k] ω ∈ Optimization.hilbertSubdiff f (x k ω)) :
    2 * ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      ∫ ω, Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar) ∂μ -
        ∫ ω, Optimization.weightedNormSq (A (k + 1) ω) (x (k + 1) ω - xStar) ∂μ +
        ∫ ω, Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω) ∂μ := by
  have heq : (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω) (x (k + 1) ω - xStar)) =
      fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar) -
        2 * ⟪g k ω, x k ω - xStar⟫_ℝ + Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω) := by
    ext ω
    exact unconstrained_step_identity_posDef (hA_next_pd ω) (x k ω) (x (k + 1) ω) (g k ω) xStar
      (hx_succ ω)
  have hint_sub : Integrable (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar) -
      2 * ⟪g k ω, x k ω - xStar⟫_ℝ) μ :=
    hnorm_x_curr_int.sub (hinner_x_int.const_mul 2)
  have hint_z : ∫ ω, Optimization.weightedNormSq (A (k + 1) ω) (x (k + 1) ω - xStar) ∂μ =
      ∫ ω, Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar) ∂μ -
        2 * ∫ ω, ⟪g k ω, x k ω - xStar⟫_ℝ ∂μ +
        ∫ ω, Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω) ∂μ := by
    rw [heq, integral_add hint_sub hnorm_g_int,
      integral_sub hnorm_x_curr_int (hinner_x_int.const_mul 2), integral_const_mul]
  have hx_sub_meas : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - xStar) :=
    hx_meas.sub stronglyMeasurable_const
  have hinner_rew : (fun ω ↦ ⟪g k ω, x k ω - xStar⟫_ℝ) =
      fun ω ↦ ⟪x k ω - xStar, g k ω⟫_ℝ := by
    ext ω; exact real_inner_comm _ _
  have hinner_int' : Integrable (fun ω ↦ ⟪x k ω - xStar, g k ω⟫_ℝ) μ := by
    simpa [hinner_rew] using hinner_x_int
  have hpull : μ[fun ω ↦ ⟪g k ω, x k ω - xStar⟫_ℝ | ℱ k] =ᵐ[μ]
      fun ω ↦ ⟪μ[g k | ℱ k] ω, x k ω - xStar⟫_ℝ := by
    rw [hinner_rew]
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hx_sub_meas
      hinner_int' hg_int] with ω hω
    change μ[fun ω ↦ ⟪x k ω - xStar, g k ω⟫_ℝ | ℱ k] ω =
      ⟪x k ω - xStar, μ[g k | ℱ k] ω⟫_ℝ at hω
    rw [hω, real_inner_comm]
  have hsub_ae : (fun ω ↦ f (x k ω) - f xStar) ≤ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ ⟪g k ω', x k ω' - xStar⟫_ℝ | ℱ k] ω := by
    filter_upwards [hpull, hunbiased] with ω hpullω hunbω
    rw [hpullω]
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hunbω xStar
    have hneg : -⟪μ[g k | ℱ k] ω, x k ω - xStar⟫_ℝ = ⟪μ[g k | ℱ k] ω, xStar - x k ω⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hf_le : ∫ ω, (f (x k ω) - f xStar) ∂μ ≤ ∫ ω, ⟪g k ω, x k ω - xStar⟫_ℝ ∂μ := by
    have h1 := integral_mono_ae hf_int integrable_condExp hsub_ae
    rw [integral_condExp (ℱ.le k)] at h1
    exact h1
  linarith

omit [IsProbabilityMeasure μ] in
private lemma sum_weightedNormSq_telescoping
    (A : ℕ → Ω₀ → Matrix (Fin d) (Fin d) ℝ)
    (x : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hA_pd : ∀ k ω, (A k ω).PosDef)
    (hnorm_x_next_int : ∀ k ≤ n,
      Integrable (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar)) μ)
    (hnorm_x_curr_int : ∀ k ≤ n + 1,
      Integrable (fun ω ↦ Optimization.weightedNormSq (A k ω) (x k ω - xStar)) μ) :
    (∫ ω, Optimization.weightedNormSq (A 1 ω) (x 0 ω - xStar) ∂μ -
      ∫ ω, Optimization.weightedNormSq (A 1 ω) (x 1 ω - xStar) ∂μ) +
      (∑ k ∈ Finset.Icc 1 n,
        ∫ ω, Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar) ∂μ -
        ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, Optimization.weightedNormSq (A (k + 1) ω) (x (k + 1) ω - xStar) ∂μ) ≤
      ∫ ω, Optimization.weightedNormSq (A 1 ω) (x 0 ω - xStar) ∂μ +
        ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, Optimization.weightedNormSq (A (k + 1) ω - A k ω) (x k ω - xStar) ∂μ := by
  have hrew_diff : ∀ k ∈ Finset.Icc 1 n,
      ∫ ω, Optimization.weightedNormSq (A (k + 1) ω - A k ω) (x k ω - xStar) ∂μ =
        ∫ ω, Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar) ∂μ -
          ∫ ω, Optimization.weightedNormSq (A k ω) (x k ω - xStar) ∂μ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have heq : (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω - A k ω) (x k ω - xStar)) =
        fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar) -
          Optimization.weightedNormSq (A k ω) (x k ω - xStar) := by
      ext ω
      exact Optimization.weightedNormSq_sub_matrix (A (k + 1) ω) (A k ω) (x k ω - xStar)
    rw [heq, integral_sub (hnorm_x_next_int k hk.2)
      (hnorm_x_curr_int k (Nat.le_trans hk.2 (Nat.le_succ n)))]
  rw [Finset.sum_congr rfl hrew_diff]
  have hteles : ∀ m : ℕ,
      (∫ ω, Optimization.weightedNormSq (A 1 ω) (x 0 ω - xStar) ∂μ -
        ∫ ω, Optimization.weightedNormSq (A 1 ω) (x 1 ω - xStar) ∂μ) +
        ∑ k ∈ Finset.Icc 1 m,
          (∫ ω, Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar) ∂μ -
            ∫ ω, Optimization.weightedNormSq (A (k + 1) ω) (x (k + 1) ω - xStar) ∂μ) =
        ∫ ω, Optimization.weightedNormSq (A 1 ω) (x 0 ω - xStar) ∂μ +
          ∑ k ∈ Finset.Icc 1 m,
            (∫ ω, Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar) ∂μ -
              ∫ ω, Optimization.weightedNormSq (A k ω) (x k ω - xStar) ∂μ) -
          ∫ ω, Optimization.weightedNormSq (A (m + 1) ω) (x (m + 1) ω - xStar) ∂μ := by
    intro m
    induction m with
    | zero => simp
    | succ j ihj =>
      have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      linarith
  rw [← Finset.sum_sub_distrib, hteles n]
  have hlast_nn :
      0 ≤ ∫ ω, Optimization.weightedNormSq (A (n + 1) ω) (x (n + 1) ω - xStar) ∂μ :=
    integral_nonneg fun ω ↦ Optimization.weightedNormSq_nonneg (hA_pd (n + 1) ω).posSemidef _
  linarith

private lemma telescoped_bound_unconstrained_posDef_aux
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : ℕ → Ω₀ → Matrix (Fin d) (Fin d) ℝ)
    (x g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hA_pd : ∀ k ω, (A k ω).PosDef)
    (hx_succ : ∀ k ω, x (k + 1) ω = x k ω - (A (k + 1) ω)⁻¹.toEuclideanLin (g k ω))
    (hx_meas : ∀ k ≤ n, StronglyMeasurable[ℱ k] (x k))
    (hg_int : ∀ k ≤ n, Integrable (g k) μ)
    (hinner_x_int : ∀ k ≤ n, Integrable (fun ω ↦ ⟪g k ω, x k ω - xStar⟫_ℝ) μ)
    (hnorm_x_next_int : ∀ k ≤ n,
      Integrable (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar)) μ)
    (hnorm_x_curr_int : ∀ k ≤ n + 1,
      Integrable (fun ω ↦ Optimization.weightedNormSq (A k ω) (x k ω - xStar)) μ)
    (hnorm_g_int : ∀ k ≤ n,
      Integrable (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω)) μ)
    (hf_int : ∀ k ≤ n, Integrable (fun ω ↦ f (x k ω) - f xStar) μ)
    (hρ_fn_nn : 0 ≤ ρ * ∫ ω, (f (x n ω) - f xStar) ∂μ)
    (hunbiased : ∀ k ≤ n, ∀ᵐ ω ∂μ, μ[g k | ℱ k] ω ∈ Optimization.hilbertSubdiff f (x k ω))
    (hρ_inner : ∀ k ∈ Finset.Icc 1 n,
      0 ≤ -ρ * ∫ ω, Optimization.weightedInner (A k ω)⁻¹ (g k ω) (g (k - 1) ω) ∂μ +
        ρ * (∫ ω, (f (x (k - 1) ω) - f xStar) ∂μ - ∫ ω, (f (x k ω) - f xStar) ∂μ))
    (h_term_int : ∀ k ∈ Finset.Icc 1 n,
      Integrable (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω) -
        ρ * Optimization.weightedInner (A k ω)⁻¹ (g k ω) (g (k - 1) ω)) μ) :
    2 * ∑ k ∈ Finset.range (n + 1), ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      ∫ ω, Optimization.weightedNormSq (A 1 ω) (x 0 ω - xStar) ∂μ +
        ρ * ∫ ω, (f (x 0 ω) - f xStar) ∂μ +
        ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, Optimization.weightedNormSq (A (k + 1) ω - A k ω) (x k ω - xStar) ∂μ +
        ∑ k ∈ Finset.range (n + 1),
          ∫ ω, (Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω) -
            ρ * Optimization.weightedInner (A k ω)⁻¹ (g k ω)
              (prevGrad (fun k ↦ g k) k ω)) ∂μ := by
  have hbase := unconstrained_onestep_expected_posDef A x g xStar 0 (hA_pd 1) (hx_succ 0)
    (hx_meas 0 (Nat.zero_le n)) (hg_int 0 (Nat.zero_le n)) (hinner_x_int 0 (Nat.zero_le n))
    (hnorm_x_next_int 0 (Nat.zero_le n))
    (hnorm_g_int 0 (Nat.zero_le n)) (hf_int 0 (Nat.zero_le n)) (hunbiased 0 (Nat.zero_le n))
  have hstep_k : ∀ k ∈ Finset.Icc 1 n,
      2 * ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
        (∫ ω, Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar) ∂μ -
          ∫ ω, Optimization.weightedNormSq (A (k + 1) ω) (x (k + 1) ω - xStar) ∂μ) -
        ρ * ∫ ω, (f (x k ω) - f xStar) ∂μ +
        ρ * ∫ ω, (f (x (k - 1) ω) - f xStar) ∂μ +
        (∫ ω, Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω) ∂μ -
          ρ * ∫ ω, Optimization.weightedInner (A k ω)⁻¹ (g k ω) (g (k - 1) ω) ∂μ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 := unconstrained_onestep_expected_posDef A x g xStar k (hA_pd (k + 1)) (hx_succ k)
      (hx_meas k hk.2) (hg_int k hk.2) (hinner_x_int k hk.2)
      (hnorm_x_next_int k hk.2)
      (hnorm_g_int k hk.2) (hf_int k hk.2) (hunbiased k hk.2)
    have h2 := hρ_inner k (Finset.mem_Icc.mpr hk)
    linarith
  have hx_tele := sum_weightedNormSq_telescoping A x xStar n hA_pd
    hnorm_x_next_int hnorm_x_curr_int
  have hf_tele := sum_suboptimality_telescoping (fun k ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ)
    ρ n hρ_fn_nn
  have hg_sum_rew :
      ∫ ω, Optimization.weightedNormSq (A 1 ω)⁻¹ (g 0 ω) ∂μ +
        (∑ k ∈ Finset.Icc 1 n, ∫ ω, Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω) ∂μ -
          ρ * ∑ k ∈ Finset.Icc 1 n,
            ∫ ω, Optimization.weightedInner (A k ω)⁻¹ (g k ω) (g (k - 1) ω) ∂μ) =
        ∑ k ∈ Finset.range (n + 1),
          ∫ ω, (Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω) -
            ρ * Optimization.weightedInner (A k ω)⁻¹ (g k ω)
              (prevGrad (fun k ↦ g k) k ω)) ∂μ := by
    rw [sum_range_eq_zero_add_Icc n]
    have h0 : ∫ ω, (Optimization.weightedNormSq (A 1 ω)⁻¹ (g 0 ω) -
        ρ * Optimization.weightedInner (A 0 ω)⁻¹ (g 0 ω)
          (prevGrad (fun k ↦ g k) 0 ω)) ∂μ =
        ∫ ω, Optimization.weightedNormSq (A 1 ω)⁻¹ (g 0 ω) ∂μ := by
      simp
    have hk_eq : ∀ k ∈ Finset.Icc 1 n,
        ∫ ω, (Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω) -
          ρ * Optimization.weightedInner (A k ω)⁻¹ (g k ω)
            (prevGrad (fun k ↦ g k) k ω)) ∂μ =
          ∫ ω, Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω) ∂μ -
            ρ * ∫ ω, Optimization.weightedInner (A k ω)⁻¹ (g k ω) (g (k - 1) ω) ∂μ := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk.1)
      rw [Nat.succ_eq_add_one]
      have hj_mem : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr hk
      have hterm := h_term_int (j + 1) hj_mem
      have hsub_int : Integrable (fun ω ↦
          ρ * Optimization.weightedInner (A (j + 1) ω)⁻¹ (g (j + 1) ω) (g j ω)) μ :=
        ((hnorm_g_int (j + 1) hk.2).sub hterm).congr (ae_of_all _ fun ω ↦ sub_sub_cancel _ _)
      simp only [prevGrad_succ, Nat.add_sub_cancel]
      rw [integral_sub (hnorm_g_int (j + 1) hk.2) hsub_int, integral_const_mul]
    rw [h0, Finset.sum_congr rfl hk_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_range_eq_zero_add_Icc n (fun k ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ), mul_add]
  have hsum_step := Finset.sum_le_sum hstep_k
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_step
  rw [← hg_sum_rew]
  linarith

/-- **Theorem 2 (`thm:telescoped-bound`, unconstrained `Matrix.PosDef` form)**:
for any sequence of symmetric positive definite matrices `A_k ≻ 0` (`(A k ω).PosDef`), `ρ ≥ 0`,
and horizon `n : ℕ`, the unconstrained update `x_{k+1} = x_k - A_{k+1}⁻¹ g_k` obeys
`2 ∑_{k=0}^n 𝔼[f(x_k) - f_*] ≤ 𝔼[‖x_0 - x_*‖_{A_1}²] + ρ 𝔼[f(x_0) - f_*]
  + ∑_{k=1}^n 𝔼[‖x_k - x_*‖_{A_{k+1} - A_k}²]
  + ∑_{k=0}^n 𝔼[‖g_k‖_{A_{k+1}⁻¹}² - ρ ⟨g_k, g_{k-1}⟩_{A_k⁻¹}]`.
Specializing to `ρ = 0` yields Equation `eq:adagrad-key-bound`. -/
theorem telescoped_bound_unconstrained_posDef
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : ℕ → Ω₀ → Matrix (Fin d) (Fin d) ℝ)
    (x g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hA_pd : ∀ k ω, (A k ω).PosDef)
    (hx_succ : ∀ k ω, x (k + 1) ω = x k ω - (A (k + 1) ω)⁻¹.toEuclideanLin (g k ω))
    (hx_meas : ∀ k ≤ n, StronglyMeasurable[ℱ k] (x k))
    (hg_int : ∀ k ≤ n, Integrable (g k) μ)
    (hinner_x_int : ∀ k ≤ n, Integrable (fun ω ↦ ⟪g k ω, x k ω - xStar⟫_ℝ) μ)
    (hinner_g_int : ∀ k ∈ Finset.Icc 1 n,
      Integrable (fun ω ↦ Optimization.weightedInner (A k ω)⁻¹ (g k ω) (g (k - 1) ω)) μ)
    (hnorm_x_next_int : ∀ k ≤ n,
      Integrable (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar)) μ)
    (hnorm_x_curr_int : ∀ k ≤ n + 1,
      Integrable (fun ω ↦ Optimization.weightedNormSq (A k ω) (x k ω - xStar)) μ)
    (hnorm_g_int : ∀ k ≤ n,
      Integrable (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω)) μ)
    (hf_int : ∀ k ≤ n, Integrable (fun ω ↦ f (x k ω) - f xStar) μ)
    (hf_min : ∀ k ≤ n, ∀ ω, f xStar ≤ f (x k ω))
    (hunbiased : ∀ k ≤ n, ∀ᵐ ω ∂μ, μ[g k | ℱ k] ω ∈ Optimization.hilbertSubdiff f (x k ω)) :
    2 * ∑ k ∈ Finset.range (n + 1), ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      ∫ ω, Optimization.weightedNormSq (A 1 ω) (x 0 ω - xStar) ∂μ +
        ρ * ∫ ω, (f (x 0 ω) - f xStar) ∂μ +
        ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, Optimization.weightedNormSq (A (k + 1) ω - A k ω) (x k ω - xStar) ∂μ +
        ∑ k ∈ Finset.range (n + 1),
          ∫ ω, (Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω) -
            ρ * Optimization.weightedInner (A k ω)⁻¹ (g k ω)
              (prevGrad (fun k ↦ g k) k ω)) ∂μ := by
  refine telescoped_bound_unconstrained_posDef_aux A x g ρ xStar n hA_pd hx_succ hx_meas hg_int
    hinner_x_int hnorm_x_next_int hnorm_x_curr_int hnorm_g_int hf_int
    (mul_nonneg hρ (integral_nonneg fun ω ↦ sub_nonneg.mpr (hf_min n le_rfl ω)))
    hunbiased ?_ ?_
  · intro k hk
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · simp
    · rw [Finset.mem_Icc] at hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk.1)
      rw [Nat.succ_eq_add_one]
      have hj_mem : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr hk
      have hae := hyper_lemma_posDef A x g hρ_pos j (hA_pd (j + 1))
        ((hx_meas j (Nat.le_trans (Nat.le_succ j) hk.2)).mono (ℱ.mono (Nat.le_succ j)))
        (hx_meas (j + 1) hk.2) (fun ω ↦ by rw [hx_succ j ω]; abel) (hg_int (j + 1) hk.2)
        (by simpa using hinner_g_int (j + 1) hj_mem) (hunbiased (j + 1) hk.2)
      have hf_diff_eq : (fun ω ↦ f (x j ω) - f (x (j + 1) ω)) =
          fun ω ↦ (f (x j ω) - f xStar) - (f (x (j + 1) ω) - f xStar) := by
        ext ω; ring
      have hf_j := hf_int j (Nat.le_trans (Nat.le_succ j) hk.2)
      have hf_j1 := hf_int (j + 1) hk.2
      have hf_diff : Integrable (fun ω ↦ f (x j ω) - f (x (j + 1) ω)) μ :=
        hf_diff_eq ▸ hf_j.sub hf_j1
      have hneg_int : Integrable (fun ω ↦
          -μ[fun ω' ↦ ρ * Optimization.weightedInner (A (j + 1) ω')⁻¹ (g (j + 1) ω') (g j ω') |
            ℱ (j + 1)] ω) μ :=
        integrable_condExp.neg
      have hmono := integral_mono_ae (integrable_zero _ _ _)
        (hneg_int.add (hf_diff.const_mul ρ)) hae
      simp only [Pi.zero_apply, Pi.add_apply, integral_zero] at hmono
      rw [integral_add hneg_int (hf_diff.const_mul ρ), integral_neg,
        integral_condExp (ℱ.le (j + 1)), integral_const_mul, integral_const_mul,
        hf_diff_eq, integral_sub hf_j hf_j1] at hmono
      simp only [Nat.add_sub_cancel]
      linarith
  · intro k hk
    exact (hnorm_g_int k (Finset.mem_Icc.mp hk).2).sub ((hinner_g_int k hk).const_mul ρ)

/-- **AdaGrad key telescoping bound (`eq:adagrad-key-bound`, `adaptive2022.tex:260–264`)**:
specialization of `telescoped_bound_unconstrained_posDef` to `ρ = 0` for any sequence of
symmetric positive definite matrices `A_k ≻ 0` and any reference point `xStar` (without assuming
`f xStar ≤ f (x k ω)`). -/
theorem adagrad_key_bound_posDef
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (A : ℕ → Ω₀ → Matrix (Fin d) (Fin d) ℝ)
    (x g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hA_pd : ∀ k ω, (A k ω).PosDef)
    (hx_succ : ∀ k ω, x (k + 1) ω = x k ω - (A (k + 1) ω)⁻¹.toEuclideanLin (g k ω))
    (hx_meas : ∀ k ≤ n, StronglyMeasurable[ℱ k] (x k))
    (hg_int : ∀ k ≤ n, Integrable (g k) μ)
    (hinner_x_int : ∀ k ≤ n, Integrable (fun ω ↦ ⟪g k ω, x k ω - xStar⟫_ℝ) μ)
    (hnorm_x_next_int : ∀ k ≤ n,
      Integrable (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω) (x k ω - xStar)) μ)
    (hnorm_x_curr_int : ∀ k ≤ n + 1,
      Integrable (fun ω ↦ Optimization.weightedNormSq (A k ω) (x k ω - xStar)) μ)
    (hnorm_g_int : ∀ k ≤ n,
      Integrable (fun ω ↦ Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω)) μ)
    (hf_int : ∀ k ≤ n, Integrable (fun ω ↦ f (x k ω) - f xStar) μ)
    (hunbiased : ∀ k ≤ n, ∀ᵐ ω ∂μ, μ[g k | ℱ k] ω ∈ Optimization.hilbertSubdiff f (x k ω)) :
    2 * ∑ k ∈ Finset.range (n + 1), ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      ∫ ω, Optimization.weightedNormSq (A 1 ω) (x 0 ω - xStar) ∂μ +
        ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, Optimization.weightedNormSq (A (k + 1) ω - A k ω) (x k ω - xStar) ∂μ +
        ∑ k ∈ Finset.range (n + 1),
          ∫ ω, Optimization.weightedNormSq (A (k + 1) ω)⁻¹ (g k ω) ∂μ := by
  have h := telescoped_bound_unconstrained_posDef_aux A x g 0 xStar n hA_pd hx_succ hx_meas
    hg_int hinner_x_int hnorm_x_next_int hnorm_x_curr_int hnorm_g_int hf_int
    (by rw [zero_mul]) hunbiased (fun _ _ ↦ by simp)
    (fun k hk ↦ by simpa using hnorm_g_int k (Finset.mem_Icc.mp hk).2)
  simpa only [zero_mul, add_zero, sub_zero] using h

private lemma diagNormSq_const (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    diagNormSq (fun _ : Fin d ↦ c) v = c * ‖v‖ ^ 2 := by
  rw [diagNormSq_def, ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma diagInner_const_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    diagInner (fun _ : Fin d ↦ c) u v = c * ⟪u, v⟫_ℝ := by
  rw [diagInner_def, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **Theorem 2 (`thm:telescoped-bound`, `adaptive2022.tex:302–310`) for Algorithm 1
(`alg:gradagrad-scalar`)**: direct instantiation of `telescoped_bound_unconstrained` to the
simplified scalar GradaGrad trajectory `scalarGradaGradTraj` and adaptive scalar proximal weights
`scalarGradaGradA`. -/
theorem telescoped_bound_scalar_gradagrad
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {γ₀ ρ r : ℝ} (hγ₀ : 0 < γ₀) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (x₀ xStar : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hg₀ : ∀ ω, g 0 ω ≠ 0)
    (hx_meas : ∀ k ≤ n,
      StronglyMeasurable[ℱ k] (fun ω ↦ (scalarGradaGradTraj γ₀ ρ r x₀ (fun t ↦ g t ω) k).x))
    (hg_int : ∀ k ≤ n, Integrable (g k) μ)
    (hinner_x_int : ∀ k ≤ n,
      Integrable (fun ω ↦
        ⟪g k ω, (scalarGradaGradTraj γ₀ ρ r x₀ (fun t ↦ g t ω) k).x - xStar⟫_ℝ) μ)
    (hinner_g_int : ∀ k ∈ Finset.Icc 1 n,
      Integrable (fun ω ↦
        (scalarGradaGradA γ₀ ρ r x₀ (fun t ↦ g t ω) (k - 1))⁻¹ * ⟪g k ω, g (k - 1) ω⟫_ℝ) μ)
    (hnorm_x_next_int : ∀ k ≤ n,
      Integrable (fun ω ↦
        scalarGradaGradA γ₀ ρ r x₀ (fun t ↦ g t ω) k *
          ‖(scalarGradaGradTraj γ₀ ρ r x₀ (fun t ↦ g t ω) k).x - xStar‖ ^ 2) μ)
    (hnorm_x_curr_int : ∀ k ∈ Finset.Icc 1 (n + 1),
      Integrable (fun ω ↦
        scalarGradaGradA γ₀ ρ r x₀ (fun t ↦ g t ω) (k - 1) *
          ‖(scalarGradaGradTraj γ₀ ρ r x₀ (fun t ↦ g t ω) k).x - xStar‖ ^ 2) μ)
    (hnorm_g_int : ∀ k ≤ n,
      Integrable (fun ω ↦
        (scalarGradaGradA γ₀ ρ r x₀ (fun t ↦ g t ω) k)⁻¹ * ‖g k ω‖ ^ 2) μ)
    (hf_int : ∀ k ≤ n,
      Integrable (fun ω ↦
        f ((scalarGradaGradTraj γ₀ ρ r x₀ (fun t ↦ g t ω) k).x) - f xStar) μ)
    (hf_min : ∀ k ≤ n, ∀ ω,
      f xStar ≤ f ((scalarGradaGradTraj γ₀ ρ r x₀ (fun t ↦ g t ω) k).x))
    (hunbiased : ∀ k ≤ n, ∀ᵐ ω ∂μ,
      μ[g k | ℱ k] ω ∈
        Optimization.hilbertSubdiff f ((scalarGradaGradTraj γ₀ ρ r x₀ (fun t ↦ g t ω) k).x)) :
    let x := fun k ω ↦ (scalarGradaGradTraj γ₀ ρ r x₀ (fun t ↦ g t ω) k).x
    let A := fun k ω ↦ scalarGradaGradA γ₀ ρ r x₀ (fun t ↦ g t ω) k
    2 * ∑ k ∈ Finset.range (n + 1), ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      ∫ ω, (A 0 ω * ‖x 0 ω - xStar‖ ^ 2) ∂μ +
        ρ * (f x₀ - f xStar) +
        ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, ((A k ω - A (k - 1) ω) * ‖x k ω - xStar‖ ^ 2) ∂μ +
        ∑ k ∈ Finset.range (n + 1),
          ∫ ω, ((A k ω)⁻¹ * ‖g k ω‖ ^ 2 -
            ρ * (if k = 0 then (0 : ℝ) else (A (k - 1) ω)⁻¹ * ⟪g k ω, g (k - 1) ω⟫_ℝ)) ∂μ := by
  dsimp only
  let x : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ (scalarGradaGradTraj γ₀ ρ r x₀ (fun t ↦ g t ω) k).x
  let A : ℕ → Ω₀ → ℝ := fun k ω ↦ scalarGradaGradA γ₀ ρ r x₀ (fun t ↦ g t ω) k
  let A_diag : ℕ → Ω₀ → Fin d → ℝ := fun k ω _ ↦ A (k - 1) ω
  have hdiagInv_const : ∀ c : ℝ, diagInv (fun _ : Fin d ↦ c) = fun _ : Fin d ↦ c⁻¹ :=
    fun _ ↦ funext fun _ ↦ diagInv_apply _ _
  have hA_pos : ∀ k ω i, 0 < A_diag k ω i :=
    fun k ω _ ↦ scalarGradaGradA_pos hγ₀ hr x₀ (fun t ↦ g t ω) (hg₀ ω) (k - 1)
  have hx_succ : ∀ k ω, x (k + 1) ω = x k ω - diagMul (diagInv (A_diag (k + 1) ω)) (g k ω) := by
    intro k ω
    dsimp only [x]
    rw [scalarGradaGradTraj_x_succ]
    ext i
    rfl
  have hinner_g_int' : ∀ k ∈ Finset.Icc 1 n,
      Integrable (fun ω ↦ diagInner (diagInv (A_diag k ω)) (g k ω) (g (k - 1) ω)) μ := fun k hk ↦ by
    simpa only [A_diag, hdiagInv_const, diagInner_const_left] using hinner_g_int k hk
  have hnorm_x_next_int' : ∀ k ≤ n,
      Integrable (fun ω ↦ diagNormSq (A_diag (k + 1) ω) (x k ω - xStar)) μ := fun k hk ↦ by
    simpa only [A_diag, diagNormSq_const, Nat.add_sub_cancel] using hnorm_x_next_int k hk
  have hnorm_x_curr_int' : ∀ k ≤ n + 1,
      Integrable (fun ω ↦ diagNormSq (A_diag k ω) (x k ω - xStar)) μ := by
    intro k hk
    rcases k with _ | j
    · simpa only [A_diag, diagNormSq_const, Nat.zero_sub, x, scalarGradaGradTraj_zero] using
        hnorm_x_next_int 0 (Nat.zero_le n)
    · simpa only [A_diag, diagNormSq_const, Nat.add_sub_cancel] using
        hnorm_x_curr_int (j + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hk⟩)
  have hnorm_g_int' : ∀ k ≤ n,
      Integrable (fun ω ↦ diagNormSq (diagInv (A_diag (k + 1) ω)) (g k ω)) μ := fun k hk ↦ by
    simpa only [A_diag, hdiagInv_const, diagNormSq_const, Nat.add_sub_cancel] using hnorm_g_int k hk
  have hmain := telescoped_bound_unconstrained A_diag x g hρ xStar n hA_pos hx_succ
    hx_meas hg_int hinner_x_int hinner_g_int' hnorm_x_next_int' hnorm_x_curr_int' hnorm_g_int'
    hf_int hf_min hunbiased
  have hterm1 : ∫ ω, diagNormSq (A_diag 1 ω) (x 0 ω - xStar) ∂μ =
      ∫ ω, (A 0 ω * ‖x 0 ω - xStar‖ ^ 2) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ diagNormSq_const (A 0 ω) (x 0 ω - xStar))
  have hterm2 : ∫ ω, (f (x 0 ω) - f xStar) ∂μ = f x₀ - f xStar := by
    have hx0_eq : ∀ ω, x 0 ω = x₀ := fun _ ↦ rfl
    simp [hx0_eq]
  have hterm3 : (∑ k ∈ Finset.Icc 1 n,
      ∫ ω, diagNormSq (fun i ↦ A_diag (k + 1) ω i - A_diag k ω i) (x k ω - xStar) ∂μ) =
      ∑ k ∈ Finset.Icc 1 n, ∫ ω, ((A k ω - A (k - 1) ω) * ‖x k ω - xStar‖ ^ 2) ∂μ :=
    Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦
      diagNormSq_const (A k ω - A (k - 1) ω) (x k ω - xStar))
  have hterm4 : (∑ k ∈ Finset.range (n + 1),
      ∫ ω, (diagNormSq (diagInv (A_diag (k + 1) ω)) (g k ω) -
        ρ * diagInner (diagInv (A_diag k ω)) (g k ω) (prevGrad (fun k ↦ g k) k ω)) ∂μ) =
      ∑ k ∈ Finset.range (n + 1),
        ∫ ω, ((A k ω)⁻¹ * ‖g k ω‖ ^ 2 -
          ρ * (if k = 0 then (0 : ℝ) else (A (k - 1) ω)⁻¹ * ⟪g k ω, g (k - 1) ω⟫_ℝ)) ∂μ := by
    refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    have hgn : diagNormSq (diagInv (A_diag (k + 1) ω)) (g k ω) = (A k ω)⁻¹ * ‖g k ω‖ ^ 2 := by
      simpa only [A_diag, hdiagInv_const, Nat.add_sub_cancel] using
        diagNormSq_const (A k ω)⁻¹ (g k ω)
    have hgin : diagInner (diagInv (A_diag k ω)) (g k ω) (prevGrad (fun k ↦ g k) k ω) =
        if k = 0 then (0 : ℝ) else (A (k - 1) ω)⁻¹ * ⟪g k ω, g (k - 1) ω⟫_ℝ := by
      cases k with
      | zero => simp
      | succ j =>
        simpa only [A_diag, hdiagInv_const, prevGrad_succ, Nat.add_sub_cancel,
          Nat.succ_ne_zero, ↓reduceIte] using
          diagInner_const_left (A j ω)⁻¹ (g (j + 1) ω) (g j ω)
    rw [hgn, hgin]
  rw [hterm1, hterm2, hterm3, hterm4] at hmain
  exact hmain

end TelescopingBounds

end Papers.arxiv_2206_06900
