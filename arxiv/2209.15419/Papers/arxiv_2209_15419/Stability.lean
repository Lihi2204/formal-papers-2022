module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Omenyi, Aloysius Ezaka, Henry O.
   Adagba, Gerald Ozoigbo, Kafayat Elebute, "A sensitivity analysis of a gonorrhoea dynamics and
   control model", arXiv:2209.15419 (v1), https://arxiv.org/abs/2209.15419. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15419.Defs
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Local and Global Stability of the Gonorrhoea Disease-Free Equilibrium

Fréchet differentiability of the six-compartment controlled vector field, characteristic polynomial
factorization and Routh–Hurwitz characterization at the disease-free equilibrium, local
exponential stability, general Lyapunov direct method on open subsets of
`EuclideanSpace ℝ (Fin 6)`, and global asymptotic stability of `diseaseFreeEquilibrium p` on
`feasibleRegion p` for the gonorrhoea transmission and control model (`arXiv:2209.15419v1`).

## Main declarations

* `Papers.arxiv_2209_15419.hasFDerivAt_controlledField`: exact Fréchet derivative bridge
  `HasFDerivAt (controlledField p) (Matrix.toEuclideanCLM (controlledJacobian p x)) x`.
* `Papers.arxiv_2209_15419.charpoly_controlledJacobian_dfe`,
  `Papers.arxiv_2209_15419.isHurwitzStable_controlledJacobian_dfe_iff`,
  `Papers.arxiv_2209_15419.dfe_localExpStability`,
  `Papers.arxiv_2209_15419.subthresholdDFEParams_isHurwitzStable`,
  `Papers.arxiv_2209_15419.subthresholdDFEParams_localExpStability`,
  `Papers.arxiv_2209_15419.paper_dfe_eigenvalue4_ne_root_subthreshold`,
  `Papers.arxiv_2209_15419.paper_dfe_eigenvalue4_ne_root_table1`: characteristic polynomial,
  Hurwitz equivalence `effectiveReproductionNumberDFE p < 1`, local exponential stability,
  concrete sub-threshold instantiation, and counterexamples refuting the published eigenvalue
  formulas at the disease-free equilibrium.
* `Papers.arxiv_2209_15419.lyapunov_asymptotic_stability`: general Lyapunov direct method for
  Lyapunov stability and local asymptotic attraction of an equilibrium on an open subset of
  `EuclideanSpace ℝ (Fin 6)`.
* `Papers.arxiv_2209_15419.lyapunovReduced_exp_decay_of_immune_ge`,
  `Papers.arxiv_2209_15419.globalAsymptoticStability_dfe_on_feasibleRegion`,
  `Papers.arxiv_2209_15419.subthresholdDFEParams_globalAsymptoticStability`: exponential decay of
  `lyapunovReduced` once passive immunity dominates `dfeImmune p`, global asymptotic stability of
  `diseaseFreeEquilibrium p` across all six compartments on `feasibleRegion p` when `p.k₂ = 1`
  and `effectiveReproductionNumberDFE p < 1`, and concrete instantiation on `subthresholdDFEParams`.

## Source correspondence

* Section 3, Theorem 3.5: `charpoly_controlledJacobian_dfe`,
  `isHurwitzStable_controlledJacobian_dfe_iff`, `dfe_localExpStability`,
  `subthresholdDFEParams_isHurwitzStable`, `subthresholdDFEParams_localExpStability`,
  `paper_dfe_eigenvalue4_ne_root_subthreshold`, `paper_dfe_eigenvalue4_ne_root_table1`.
* Section 3, Theorem 3.6: `lyapunov_asymptotic_stability`.
* Section 3, Theorem 3.7: `lyapunovReduced_exp_decay_of_immune_ge`,
  `globalAsymptoticStability_dfe_on_feasibleRegion`,
  `subthresholdDFEParams_globalAsymptoticStability`.

## Formalization Notes

* In the proof of Theorem 3.5, the `(L, I)` diagonal block of the disease-free
  Jacobian has nonzero `(L, I)` entry `θ * S₀`, so the characteristic polynomial factors into four
  linear terms and an irreducible-form quadratic `X ^ 2 + (μ₁ + μ₀) * X + (μ₁ * μ₀ - β * θ * S₀)`
  (`charpoly_controlledJacobian_dfe`). Consequently, neither `-(γ + α * (1 + k₂) + μ)` nor
  `-(-α * (1 + k₂) + γ + μ)` is an eigenvalue at `subthresholdDFEParams` or `table1Params`
  (`paper_dfe_eigenvalue4_ne_root_subthreshold`, `paper_dfe_eigenvalue4_ne_root_table1`). Moreover,
  local and global stability of `diseaseFreeEquilibrium p` require both `p.k₂ = 1` (equilibrium
  condition) and `effectiveReproductionNumberDFE p < 1`.
-/

@[expose] public section

open Filter Finset Matrix Metric Polynomial Set Topology

namespace Papers.arxiv_2209_15419

/-! ### Private Biological Parameter Accessors -/

section Helpers

private theorem bio_σ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.σ := hp.1

private theorem bio_υ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.υ := hp.2.1

private theorem bio_μ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.μ := hp.2.2.1

private theorem bio_θ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.θ := hp.2.2.2.1

private theorem bio_η {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.η := hp.2.2.2.2.1

private theorem bio_γ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.γ :=
  hp.2.2.2.2.2.1

private theorem bio_α {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.α :=
  hp.2.2.2.2.2.2.1

private theorem bio_β {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.β :=
  hp.2.2.2.2.2.2.2.1

private theorem bio_ω {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.ω :=
  hp.2.2.2.2.2.2.2.2.1

private theorem bio_δ {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 < p.δ :=
  hp.2.2.2.2.2.2.2.2.2.1

private theorem bio_f_le_one {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : p.f ≤ 1 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.1

private theorem bio_k₁_nonneg {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 ≤ p.k₁ :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem bio_k₂_nonneg {p : GonorrhoeaParams} (hp : IsBiologicalParams p) : 0 ≤ p.k₂ :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem bio_latentOut_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < p.β + p.μ + p.η * (1 + p.k₁) := by
  have hβ := bio_β hp
  have hμ := bio_μ hp
  have hη := bio_η hp
  have hk₁ := bio_k₁_nonneg hp
  positivity

private theorem bio_infOut_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < p.μ + p.γ + p.α * (1 + p.k₂) := by
  have hμ := bio_μ hp
  have hγ := bio_γ hp
  have hα := bio_α hp
  have hk₂ := bio_k₂_nonneg hp
  positivity

private theorem bio_dfeNum_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < p.μ + p.υ - p.μ * p.f := by
  have hμ := bio_μ hp
  have hυ := bio_υ hp
  have hf := bio_f_le_one hp
  nlinarith

private theorem bio_reDFE_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < effectiveReproductionNumberDFE p := by
  rw [effectiveReproductionNumberDFE_eq]
  have hσ := bio_σ hp
  have hβ := bio_β hp
  have hθ := bio_θ hp
  have hμ := bio_μ hp
  have hυ := bio_υ hp
  have hμυ : 0 < p.μ + p.υ := add_pos hμ hυ
  have hnum := bio_dfeNum_pos hp
  have hA : 0 < p.μ + p.β + p.η * (1 + p.k₁) := by
    have := bio_latentOut_pos hp
    linarith
  have hB : 0 < p.μ + p.α * (1 + p.k₂) + p.γ := by
    have := bio_infOut_pos hp
    linarith
  positivity

end Helpers

/-! ### 1. Fréchet Derivative Bridge -/

section FrechetDerivative

/-- The controlled six-compartment vector field `controlledField p` is everywhere Fréchet
differentiable on `EuclideanSpace ℝ (Fin 6)`, with derivative given by the continuous linear map
associated to `controlledJacobian p x`. -/
theorem hasFDerivAt_controlledField (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    HasFDerivAt (controlledField p)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (controlledJacobian p x)) x := by
  let L : Fin 6 → EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hL : ∀ i : Fin 6, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ y i) (L i) x :=
    fun i ↦ (L i).hasFDerivAt
  let D : Fin 6 → EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := fun i ↦
    match i with
    | 0 => -(p.υ + p.μ) • L 0
    | 1 => p.υ • L 0 - (p.θ * (1 - p.k₂)) • L 1 + p.δ • L 4 - p.μ • L 1 -
        ((p.θ * x 3) • L 1 + (p.θ * x 1) • L 3)
    | 2 => ((p.θ * x 3) • L 1 + (p.θ * x 1) • L 3) - (p.β + p.μ + p.η * (1 + p.k₁)) • L 2
    | 3 => p.β • L 2 + (p.θ * (1 - p.k₂)) • L 1 - (p.μ + p.γ + p.α * (1 + p.k₂)) • L 3
    | 4 => p.ω • L 5 - (p.μ + p.δ) • L 4
    | 5 => (p.η * (1 + p.k₁)) • L 2 + (p.α * (1 + p.k₂)) • L 3 - (p.μ + p.ω) • L 5
  have hSI : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ p.θ * y 1 * y 3)
      ((p.θ * x 3) • L 1 + (p.θ * x 1) • L 3) x := by
    have hm := ((hL 1).const_mul p.θ).mul (hL 3)
    refine hm.congr_fderiv ?_
    ext v
    simp [L]
    ring
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ p.θ * y 1 * (1 - p.k₂))
      ((p.θ * (1 - p.k₂)) • L 1) x := by
    simpa [smul_smul, mul_comm] using ((hL 1).const_mul p.θ).mul_const (1 - p.k₂)
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y 0) (D 0) x := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y 0) =
        (fun y ↦ p.f * p.σ - (p.υ + p.μ) * y 0) := by
      ext y
      exact controlledField_zero p y
    rw [hfn]
    exact ((hasFDerivAt_const (p.f * p.σ) x).sub ((hL 0).const_mul (p.υ + p.μ))).congr_fderiv
      (by ext v; simp [D]; ring)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y 1) (D 1) x := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y 1) =
        (fun y ↦ p.υ * y 0 + (1 - p.f) * p.σ - p.θ * y 1 * (1 - p.k₂) + p.δ * y 4 -
          p.μ * y 1 - p.θ * y 1 * y 3) := by
      ext y
      exact controlledField_one p y
    rw [hfn]
    have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ p.υ * y 0 + (1 - p.f) * p.σ)
        (p.υ • L 0) x :=
      (((hL 0).const_mul p.υ).add (hasFDerivAt_const ((1 - p.f) * p.σ) x)).congr_fderiv
        (by ext v; simp)
    exact ((((ha.sub hlin).add ((hL 4).const_mul p.δ)).sub ((hL 1).const_mul p.μ)).sub
      hSI).congr_fderiv (by ext v; simp [D])
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y 2) (D 2) x := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y 2) =
        (fun y ↦ p.θ * y 1 * y 3 - (p.β + p.μ + p.η * (1 + p.k₁)) * y 2) := by
      ext y
      exact controlledField_two p y
    rw [hfn]
    exact (hSI.sub ((hL 2).const_mul (p.β + p.μ + p.η * (1 + p.k₁)))).congr_fderiv
      (by ext v; simp [D])
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y 3) (D 3) x := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y 3) =
        (fun y ↦ p.β * y 2 + p.θ * y 1 * (1 - p.k₂) -
          (p.μ + p.γ + p.α * (1 + p.k₂)) * y 3) := by
      ext y
      exact controlledField_three p y
    rw [hfn]
    exact (((((hL 2).const_mul p.β).add hlin).sub
      ((hL 3).const_mul (p.μ + p.γ + p.α * (1 + p.k₂))))).congr_fderiv (by ext v; simp [D])
  have h4 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y 4) (D 4) x := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y 4) =
        (fun y ↦ p.ω * y 5 - (p.μ + p.δ) * y 4) := by
      ext y
      exact controlledField_four p y
    rw [hfn]
    exact (((hL 5).const_mul p.ω).sub ((hL 4).const_mul (p.μ + p.δ))).congr_fderiv
      (by ext v; simp [D])
  have h5 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y 5) (D 5) x := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y 5) =
        (fun y ↦ p.η * (1 + p.k₁) * y 2 + p.α * (1 + p.k₂) * y 3 - (p.μ + p.ω) * y 5) := by
      ext y
      exact controlledField_five p y
    rw [hfn]
    exact (((((hL 2).const_mul (p.η * (1 + p.k₁))).add
      ((hL 3).const_mul (p.α * (1 + p.k₂)))).sub
      ((hL 5).const_mul (p.μ + p.ω)))).congr_fderiv (by ext v; simp [D])
  have hcoord : ∀ i : Fin 6,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y i) (D i) x := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm
  have hcomp : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 6) ↦ e (fun i : Fin 6 ↦ controlledField p y i))
      ((e : (Fin 6 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 6)).comp (ContinuousLinearMap.pi D)) x :=
    (e : (Fin 6 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 6)).hasFDerivAt.comp x (hasFDerivAt_pi.mpr hcoord)
  have hfun : (fun y : EuclideanSpace ℝ (Fin 6) ↦ e (fun i : Fin 6 ↦ controlledField p y i)) =
      controlledField p := by
    ext y i
    rfl
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext h i
  fin_cases i
  · simp [e, D, L, Matrix.mulVec, dotProduct, Fin.sum_univ_six, controlledJacobian_apply]
  all_goals
    simp [e, D, L, Matrix.mulVec, dotProduct, Fin.sum_univ_six, controlledJacobian_apply]
    ring

end FrechetDerivative

/-! ### 2. DFE Characteristic Polynomial, Hurwitz Equivalence, Local Stability & Errata -/

section LocalStabilityAndErrata

private lemma charpoly_of_block_upper_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (N : Matrix (α ⊕ β) (α ⊕ β) ℝ)
    (h : ∀ i j, N (Sum.inl i) (Sum.inr j) = 0) :
    N.charpoly =
      (N.submatrix Sum.inl Sum.inl).charpoly * (N.submatrix Sum.inr Sum.inr).charpoly := by
  have hN : N = Matrix.fromBlocks (N.submatrix Sum.inl Sum.inl) 0
      (N.submatrix Sum.inr Sum.inl) (N.submatrix Sum.inr Sum.inr) := by
    ext (i | i) (j | j)
    · rfl
    · exact h i j
    · rfl
    · rfl
  conv_lhs => rw [hN, Matrix.charpoly_fromBlocks_zero₁₂]

private lemma charpoly_fin_one (N : Matrix (Fin 1) (Fin 1) ℝ) :
    N.charpoly = Polynomial.X - Polynomial.C (N 0 0) := by
  have hN : N = Matrix.diagonal (fun _ : Fin 1 ↦ N 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  rw [hN, Matrix.charpoly_diagonal]
  simp

private def dfeBlockEquiv :
    Fin 6 ≃ Fin 1 ⊕ (Fin 2 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1))) where
  toFun i :=
    match i with
    | 0 => Sum.inl 0
    | 1 => Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))
    | 2 => Sum.inr (Sum.inl 0)
    | 3 => Sum.inr (Sum.inl 1)
    | 4 => Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))
    | 5 => Sum.inr (Sum.inr (Sum.inl 0))
  invFun x :=
    match x with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl 0) => 2
    | Sum.inr (Sum.inl 1) => 3
    | Sum.inr (Sum.inr (Sum.inl _)) => 5
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 4
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | (i | (i | (i | i))) <;> fin_cases i <;> rfl

/-- Exact factored characteristic polynomial of the Jacobian `controlledJacobian p E₀` at the
disease-free equilibrium `E₀` when `p.k₂ = 1`. -/
theorem charpoly_controlledJacobian_dfe (p : GonorrhoeaParams) (hk₂ : p.k₂ = 1) :
    (controlledJacobian p (diseaseFreeEquilibrium p)).charpoly =
      (Polynomial.X + Polynomial.C (p.μ + p.υ)) *
        (Polynomial.X + Polynomial.C p.μ) *
        (Polynomial.X + Polynomial.C (p.μ + p.δ)) *
        (Polynomial.X + Polynomial.C (p.μ + p.ω)) *
        (Polynomial.X ^ 2 +
          Polynomial.C
            ((p.β + p.μ + p.η * (1 + p.k₁)) + (p.μ + p.γ + p.α * (1 + p.k₂))) *
            Polynomial.X +
          Polynomial.C
            ((p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)) -
              p.β * p.θ * dfeSusceptible p)) := by
  let N := Matrix.reindex dfeBlockEquiv dfeBlockEquiv
    (controlledJacobian p (diseaseFreeEquilibrium p))
  have hchar : (controlledJacobian p (diseaseFreeEquilibrium p)).charpoly = N.charpoly :=
    (Matrix.charpoly_reindex dfeBlockEquiv
      (controlledJacobian p (diseaseFreeEquilibrium p))).symm
  rw [hchar]
  have h1 : N.charpoly =
      (N.submatrix Sum.inl Sum.inl).charpoly * (N.submatrix Sum.inr Sum.inr).charpoly :=
    charpoly_of_block_upper_zero N fun i j ↦ by
      fin_cases i
      rcases j with j | (j | (j | j)) <;> fin_cases j <;>
        simp [N, dfeBlockEquiv, controlledJacobian_apply]
  let N₂ := N.submatrix Sum.inr Sum.inr
  have h2 : N₂.charpoly =
      (N₂.submatrix Sum.inl Sum.inl).charpoly * (N₂.submatrix Sum.inr Sum.inr).charpoly :=
    charpoly_of_block_upper_zero N₂ fun i j ↦ by
      fin_cases i <;> rcases j with j | (j | j) <;> fin_cases j <;>
        simp [N₂, N, dfeBlockEquiv, controlledJacobian_apply, hk₂]
  let N₃ := N₂.submatrix Sum.inr Sum.inr
  have h3 : N₃.charpoly =
      (N₃.submatrix Sum.inl Sum.inl).charpoly * (N₃.submatrix Sum.inr Sum.inr).charpoly :=
    charpoly_of_block_upper_zero N₃ fun i j ↦ by
      fin_cases i
      rcases j with j | j <;> fin_cases j <;>
        simp [N₃, N₂, N, dfeBlockEquiv, controlledJacobian_apply]
  let N₄ := N₃.submatrix Sum.inr Sum.inr
  have h4 : N₄.charpoly =
      (N₄.submatrix Sum.inl Sum.inl).charpoly * (N₄.submatrix Sum.inr Sum.inr).charpoly :=
    charpoly_of_block_upper_zero N₄ fun i j ↦ by
      fin_cases i
      fin_cases j
      simp [N₄, N₃, N₂, N, dfeBlockEquiv, controlledJacobian_apply]
  have hb1 : (N.submatrix Sum.inl Sum.inl).charpoly =
      Polynomial.X + Polynomial.C (p.μ + p.υ) := by
    rw [charpoly_fin_one]
    simp [N, dfeBlockEquiv, controlledJacobian_apply, sub_eq_add_neg, add_comm]
  have hb2 : (N₂.submatrix Sum.inl Sum.inl).charpoly =
      Polynomial.X ^ 2 +
        Polynomial.C ((p.β + p.μ + p.η * (1 + p.k₁)) + (p.μ + p.γ + p.α * (1 + p.k₂))) *
          Polynomial.X +
        Polynomial.C ((p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)) -
          p.β * p.θ * dfeSusceptible p) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [N₂, N, dfeBlockEquiv, controlledJacobian_apply]
    ring
  have hb3 : (N₃.submatrix Sum.inl Sum.inl).charpoly =
      Polynomial.X + Polynomial.C (p.μ + p.ω) := by
    rw [charpoly_fin_one]
    simp [N₃, N₂, N, dfeBlockEquiv, controlledJacobian_apply, sub_eq_add_neg]
  have hb4 : (N₄.submatrix Sum.inl Sum.inl).charpoly =
      Polynomial.X + Polynomial.C (p.μ + p.δ) := by
    rw [charpoly_fin_one]
    simp [N₄, N₃, N₂, N, dfeBlockEquiv, controlledJacobian_apply, sub_eq_add_neg]
  have hb5 : (N₄.submatrix Sum.inr Sum.inr).charpoly =
      Polynomial.X + Polynomial.C p.μ := by
    rw [charpoly_fin_one]
    simp [N₄, N₃, N₂, N, dfeBlockEquiv, controlledJacobian_apply, hk₂, sub_eq_add_neg]
  rw [h1, h2, h3, h4, hb1, hb2, hb3, hb4, hb5]
  ring

/-- Routh–Hurwitz spectral stability equivalence at the disease-free equilibrium: under
biological parameters and `p.k₂ = 1`, `controlledJacobian p (diseaseFreeEquilibrium p)` is
Hurwitz stable if and only if `effectiveReproductionNumberDFE p < 1`. -/
theorem isHurwitzStable_controlledJacobian_dfe_iff {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) (hk₂ : p.k₂ = 1) :
    (controlledJacobian p (diseaseFreeEquilibrium p)).IsHurwitzStable ↔
      effectiveReproductionNumberDFE p < 1 := by
  have hμ := bio_μ hp
  have hυ := bio_υ hp
  have hδ := bio_δ hp
  have hω := bio_ω hp
  have hA := bio_latentOut_pos hp
  have hB := bio_infOut_pos hp
  let A : ℝ := p.β + p.μ + p.η * (1 + p.k₁)
  let B : ℝ := p.μ + p.γ + p.α * (1 + p.k₂)
  let q : ℝ := A * B - p.β * p.θ * dfeSusceptible p
  rw [Matrix.isHurwitzStable_iff]
  have hchar : ∀ z : ℂ,
      Polynomial.aeval z (controlledJacobian p (diseaseFreeEquilibrium p)).charpoly = 0 ↔
        z = -((p.μ + p.υ : ℝ) : ℂ) ∨ z = -((p.μ : ℝ) : ℂ) ∨
          z = -((p.μ + p.δ : ℝ) : ℂ) ∨ z = -((p.μ + p.ω : ℝ) : ℂ) ∨
          z ^ 2 + ((A + B : ℝ) : ℂ) * z + (q : ℂ) = 0 := by
    intro z
    rw [charpoly_controlledJacobian_dfe p hk₂]
    simp only [map_mul, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C, Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_one, eq_neg_iff_add_eq_zero, mul_eq_zero, A, B, q,
      or_assoc]
  have hquad_iff :
      (∀ z : ℂ, Polynomial.aeval z (controlledJacobian p (diseaseFreeEquilibrium p)).charpoly = 0 →
        z.re < 0) ↔
      (∀ z : ℂ, z ^ 2 + ((A + B : ℝ) : ℂ) * z + (q : ℂ) = 0 → z.re < 0) := by
    constructor
    · intro h z hz
      exact h z ((hchar z).mpr (Or.inr (Or.inr (Or.inr (Or.inr hz)))))
    · intro h z hz
      rcases (hchar z).mp hz with rfl | rfl | rfl | rfl | hz
      · simp only [Complex.neg_re, Complex.ofReal_re]; linarith
      · simp only [Complex.neg_re, Complex.ofReal_re]; linarith
      · simp only [Complex.neg_re, Complex.ofReal_re]; linarith
      · simp only [Complex.neg_re, Complex.ofReal_re]; linarith
      · exact h z hz
  rw [hquad_iff, ODE.forall_re_neg_of_quadratic_iff (A + B) q]
  have hAB_pos : 0 < A + B := add_pos hA hB
  have hprod_pos : 0 < A * B := mul_pos hA hB
  have hre_eq : effectiveReproductionNumberDFE p = p.β * p.θ * dfeSusceptible p / (A * B) := by
    rw [effectiveReproductionNumberDFE_def, effectiveReproductionNumber_def]
  rw [hre_eq, div_lt_one hprod_pos]
  exact ⟨fun ⟨_, hq⟩ ↦ by dsimp [q] at hq; linarith,
    fun hlt ↦ ⟨hAB_pos, by dsimp [q]; linarith⟩⟩

/-- Local exponential stability of the disease-free equilibrium `diseaseFreeEquilibrium p` when
`IsBiologicalParams p`, `p.k₂ = 1`, and `effectiveReproductionNumberDFE p < 1`. -/
theorem dfe_localExpStability {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) (hk₂ : p.k₂ = 1)
    (hre : effectiveReproductionNumberDFE p < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 6), ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (controlledField p (x t)) (Set.Ici 0) t) →
        ‖x 0 - diseaseFreeEquilibrium p‖ < δ →
        (∀ t ≥ (0 : ℝ),
          ‖x t - diseaseFreeEquilibrium p‖ < r ∧
            ‖x t - diseaseFreeEquilibrium p‖ ≤
              K * Real.exp (-α * t) * ‖x 0 - diseaseFreeEquilibrium p‖) ∧
          Filter.Tendsto x Filter.atTop (𝓝 (diseaseFreeEquilibrium p)) := by
  have hf0 : controlledField p (diseaseFreeEquilibrium p) = 0 :=
    (controlledField_diseaseFreeEquilibrium_eq_zero_iff hp).mpr hk₂
  have hfderiv : HasFDerivAt (controlledField p)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (controlledJacobian p (diseaseFreeEquilibrium p)))
      (diseaseFreeEquilibrium p) :=
    hasFDerivAt_controlledField p (diseaseFreeEquilibrium p)
  have hA :
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (controlledJacobian p (diseaseFreeEquilibrium p))).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr
      ((isHurwitzStable_controlledJacobian_dfe_iff hp hk₂).mpr hre)
  obtain ⟨δ, hδ, K, hK, α, hα, hdecay⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr hf0 hfderiv hA
  refine ⟨δ, hδ, K, hK, α, hα, fun x hx_cont hx_deriv hx0 ↦ ⟨hdecay x hx_cont hx_deriv hx0, ?_⟩⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t ↦ K * Real.exp (-α * t) * ‖x 0 - diseaseFreeEquilibrium p‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hdecay x hx_cont hx_deriv hx0 t ht).2
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa [mul_zero, zero_mul] using
      (hexp.const_mul K).mul_const ‖x 0 - diseaseFreeEquilibrium p‖

/-- The disease-free Jacobian at `subthresholdDFEParams` is Hurwitz stable. -/
theorem subthresholdDFEParams_isHurwitzStable :
    (controlledJacobian subthresholdDFEParams
      (diseaseFreeEquilibrium subthresholdDFEParams)).IsHurwitzStable :=
  (isHurwitzStable_controlledJacobian_dfe_iff subthresholdDFEParams_isBiological rfl).mpr
    subthresholdDFEParams_re_lt_one

/-- Local exponential stability of the disease-free equilibrium at `subthresholdDFEParams`. -/
theorem subthresholdDFEParams_localExpStability {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 6), ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (controlledField subthresholdDFEParams (x t)) (Set.Ici 0) t) →
        ‖x 0 - diseaseFreeEquilibrium subthresholdDFEParams‖ < δ →
        (∀ t ≥ (0 : ℝ),
          ‖x t - diseaseFreeEquilibrium subthresholdDFEParams‖ < r ∧
            ‖x t - diseaseFreeEquilibrium subthresholdDFEParams‖ ≤
              K * Real.exp (-α * t) *
                ‖x 0 - diseaseFreeEquilibrium subthresholdDFEParams‖) ∧
          Filter.Tendsto x Filter.atTop
            (𝓝 (diseaseFreeEquilibrium subthresholdDFEParams)) :=
  dfe_localExpStability subthresholdDFEParams_isBiological rfl subthresholdDFEParams_re_lt_one hr

private theorem table1_σ : table1Params.σ = 2 / 5 := rfl
private theorem table1_υ : table1Params.υ = 2 / 5 := rfl
private theorem table1_μ : table1Params.μ = 1 / 5 := rfl
private theorem table1_θ : table1Params.θ = 1 / 2 := rfl
private theorem table1_η : table1Params.η = 1 / 10 := rfl
private theorem table1_γ : table1Params.γ = 1 / 100 := rfl
private theorem table1_α : table1Params.α = 1 / 5 := rfl
private theorem table1_β : table1Params.β = 1 / 100 := rfl
private theorem table1_ω : table1Params.ω = 7 / 10 := rfl
private theorem table1_δ : table1Params.δ = 4 / 5 := rfl
private theorem table1_f : table1Params.f = 91 / 100 := rfl
private theorem table1_k₁ : table1Params.k₁ = 1 / 2 := rfl
private theorem table1_k₂ : table1Params.k₂ = 4 / 5 := rfl

private theorem subthreshold_σ : subthresholdDFEParams.σ = 2 / 5 := rfl
private theorem subthreshold_υ : subthresholdDFEParams.υ = 2 / 5 := rfl
private theorem subthreshold_μ : subthresholdDFEParams.μ = 1 / 5 := rfl
private theorem subthreshold_θ : subthresholdDFEParams.θ = 1 / 2 := rfl
private theorem subthreshold_η : subthresholdDFEParams.η = 1 / 10 := rfl
private theorem subthreshold_γ : subthresholdDFEParams.γ = 1 / 100 := rfl
private theorem subthreshold_α : subthresholdDFEParams.α = 1 / 5 := rfl
private theorem subthreshold_β : subthresholdDFEParams.β = 1 / 100 := rfl
private theorem subthreshold_ω : subthresholdDFEParams.ω = 7 / 10 := rfl
private theorem subthreshold_δ : subthresholdDFEParams.δ = 4 / 5 := rfl
private theorem subthreshold_f : subthresholdDFEParams.f = 91 / 100 := rfl
private theorem subthreshold_k₁ : subthresholdDFEParams.k₁ = 1 / 2 := rfl
private theorem subthreshold_k₂ : subthresholdDFEParams.k₂ = 1 := rfl

private lemma det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  rw [Fin.zero_succAbove, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  norm_num
  ring

private lemma det_fin_five (A : Matrix (Fin 5) (Fin 5) ℝ) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det -
        A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
        A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
        A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det +
        A 0 4 * (A.submatrix Fin.succ (Fin.succAbove 4)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  norm_num
  ring

/-- Counterexample at `subthresholdDFEParams` refuting the paper's published fourth eigenvalue
formulas `-(γ + α * (1 + k₂) + μ)` and `-(-α * (1 + k₂) + γ + μ)` at the disease-free
equilibrium. -/
theorem paper_dfe_eigenvalue4_ne_root_subthreshold :
    let p := subthresholdDFEParams
    let J := controlledJacobian p (diseaseFreeEquilibrium p)
    J.charpoly.eval (-(p.γ + p.α * (1 + p.k₂) + p.μ)) ≠ 0 ∧
      J.charpoly.eval (-(-p.α * (1 + p.k₂) + p.γ + p.μ)) ≠ 0 := by
  dsimp only
  rw [charpoly_controlledJacobian_dfe subthresholdDFEParams rfl, dfeSusceptible_def,
    subthreshold_σ, subthreshold_υ, subthreshold_μ, subthreshold_θ, subthreshold_η,
    subthreshold_γ, subthreshold_α, subthreshold_β, subthreshold_ω, subthreshold_δ,
    subthreshold_f, subthreshold_k₁, subthreshold_k₂]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  constructor <;> norm_num

/-- Counterexample at `table1Params` refuting the paper's published fourth eigenvalue formulas
`-(γ + α * (1 + k₂) + μ)` and `-(-α * (1 + k₂) + γ + μ)` at the disease-free equilibrium. -/
theorem paper_dfe_eigenvalue4_ne_root_table1 :
    let p := table1Params
    let J := controlledJacobian p (diseaseFreeEquilibrium p)
    J.charpoly.eval (-(p.γ + p.α * (1 + p.k₂) + p.μ)) ≠ 0 ∧
      J.charpoly.eval (-(-p.α * (1 + p.k₂) + p.γ + p.μ)) ≠ 0 := by
  dsimp only
  let N := Matrix.reindex dfeBlockEquiv dfeBlockEquiv
    (controlledJacobian table1Params (diseaseFreeEquilibrium table1Params))
  have hchar :
      (controlledJacobian table1Params (diseaseFreeEquilibrium table1Params)).charpoly =
        N.charpoly :=
    (Matrix.charpoly_reindex dfeBlockEquiv
      (controlledJacobian table1Params (diseaseFreeEquilibrium table1Params))).symm
  have h1 : N.charpoly =
      (N.submatrix Sum.inl Sum.inl).charpoly * (N.submatrix Sum.inr Sum.inr).charpoly :=
    charpoly_of_block_upper_zero N fun i j ↦ by
      fin_cases i
      rcases j with j | (j | (j | j)) <;> fin_cases j <;>
        simp [N, dfeBlockEquiv, controlledJacobian_apply]
  let e₅ : Fin 5 ≃ Fin 2 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) :=
    { toFun := fun i ↦
        match i with
        | 0 => Sum.inl 0
        | 1 => Sum.inl 1
        | 2 => Sum.inr (Sum.inl 0)
        | 3 => Sum.inr (Sum.inr (Sum.inl 0))
        | 4 => Sum.inr (Sum.inr (Sum.inr 0))
      invFun := fun x ↦
        match x with
        | Sum.inl 0 => 0
        | Sum.inl 1 => 1
        | Sum.inr (Sum.inl _) => 2
        | Sum.inr (Sum.inr (Sum.inl _)) => 3
        | Sum.inr (Sum.inr (Sum.inr _)) => 4
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with i | (i | (i | i)) <;> fin_cases i <;> rfl }
  let M₅ : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.reindex e₅.symm e₅.symm (N.submatrix Sum.inr Sum.inr)
  have hM₅ : (N.submatrix Sum.inr Sum.inr).charpoly = M₅.charpoly :=
    (Matrix.charpoly_reindex e₅.symm (N.submatrix Sum.inr Sum.inr)).symm
  have hM₅_eq : ∀ lam : ℝ, M₅.charpoly.eval lam =
      (lam - M₅ 0 0) * ((Matrix.scalar (Fin 5) lam - M₅).submatrix Fin.succ (Fin.succAbove 0)).det -
        (-M₅ 0 1) *
          ((Matrix.scalar (Fin 5) lam - M₅).submatrix Fin.succ (Fin.succAbove 1)).det := by
    intro lam
    rw [Matrix.eval_charpoly, det_fin_five]
    have h00 : (Matrix.scalar (Fin 5) lam - M₅) 0 0 = lam - M₅ 0 0 := by simp
    have h01 : (Matrix.scalar (Fin 5) lam - M₅) 0 1 = -M₅ 0 1 := by simp
    have h02 : (Matrix.scalar (Fin 5) lam - M₅) 0 2 = 0 := by
      simp [M₅, N, e₅, dfeBlockEquiv, controlledJacobian_apply]
    have h03 : (Matrix.scalar (Fin 5) lam - M₅) 0 3 = 0 := by
      simp [M₅, N, e₅, dfeBlockEquiv, controlledJacobian_apply]
    have h04 : (Matrix.scalar (Fin 5) lam - M₅) 0 4 = 0 := by
      simp [M₅, N, e₅, dfeBlockEquiv, controlledJacobian_apply]
    rw [h00, h01, h02, h03, h04]
    ring
  have hs10 : Fin.succAbove (1 : Fin 5) 0 = 0 := rfl
  have hs11 : Fin.succAbove (1 : Fin 5) 1 = 2 := rfl
  have hs12 : Fin.succAbove (1 : Fin 5) 2 = 3 := rfl
  have hs13 : Fin.succAbove (1 : Fin 5) 3 = 4 := rfl
  rw [hchar, h1, hM₅, charpoly_fin_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    hM₅_eq, det_fin_four]
  simp only [M₅, N, e₅, dfeBlockEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.zero_succAbove, hs10, hs11, hs12, hs13, Fin.isValue,
    controlledJacobian_apply, diseaseFreeEquilibrium_one, diseaseFreeEquilibrium_three,
    dfeSusceptible_def, table1_σ, table1_υ, table1_μ, table1_θ, table1_η, table1_γ, table1_α,
    table1_β, table1_ω, table1_δ, table1_f, table1_k₁, table1_k₂]
  constructor <;> norm_num

end LocalStabilityAndErrata

/-! ### 3. General Lyapunov Direct Method on Open Subsets of `EuclideanSpace ℝ (Fin 6)` -/

section LyapunovDirectMethod

private lemma lyapunov_stability_part
    {D : Set (EuclideanSpace ℝ (Fin 6))}
    {f : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)}
    {xStar : EuclideanSpace ℝ (Fin 6)} (hxStar : xStar ∈ D) (hxStar_eq : f xStar = 0)
    {V : EuclideanSpace ℝ (Fin 6) → ℝ}
    {V' : EuclideanSpace ℝ (Fin 6) → (EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ)}
    (hV_cont : ContinuousOn V D) (hV_deriv : ∀ x ∈ D, HasFDerivAt V (V' x) x)
    (hV_zero : V xStar = 0)
    (hV_pos : ∀ x ∈ D, x ≠ xStar → 0 < V x)
    (hVd_neg : ∀ x ∈ D, x ≠ xStar → V' x (f x) < 0)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁_closed : Metric.closedBall xStar r₁ ⊆ D) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 6),
      ContinuousOn x (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
      ‖x 0 - xStar‖ < δ → ∀ t ≥ (0 : ℝ), x t ∈ D ∧ ‖x t - xStar‖ < ε := by
  intro ε hε
  let r : ℝ := min ε r₁
  have hr : 0 < r := lt_min hε hr₁
  have hr_closed : Metric.closedBall xStar r ⊆ D :=
    (Metric.closedBall_subset_closedBall (min_le_right ε r₁)).trans hr₁_closed
  have hr_sphere : Metric.sphere xStar r ⊆ D := Metric.sphere_subset_closedBall.trans hr_closed
  let z₀ : EuclideanSpace ℝ (Fin 6) :=
    xStar + r • EuclideanSpace.single (0 : Fin 6) (1 : ℝ)
  have hz₀ : z₀ ∈ Metric.sphere xStar r := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, PiLp.norm_single, norm_one, mul_one]
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
    (isCompact_sphere xStar r).exists_isMinOn ⟨z₀, hz₀⟩ (hV_cont.mono hr_sphere)
  have hy₀_ne : y₀ ≠ xStar :=
    dist_ne_zero.mp (by rw [Metric.mem_sphere.mp hy₀_mem]; exact hr.ne')
  let m : ℝ := V y₀
  have hm : 0 < m := hV_pos y₀ (hr_sphere hy₀_mem) hy₀_ne
  obtain ⟨δ₁, hδ₁, hVδ₁⟩ :=
    Metric.continuousAt_iff.mp (hV_deriv xStar hxStar).continuousAt m hm
  let δ : ℝ := min δ₁ (r / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hr)
  have hδ_lt_r : δ < r := (min_le_right δ₁ (r / 2)).trans_lt (half_lt_self hr)
  refine ⟨δ, hδ, fun x hx_cont hx_deriv hx0 ↦ ?_⟩
  have hball : ∀ t ≥ (0 : ℝ), ‖x t - xStar‖ < r := by
    intro t ht
    by_contra hnot
    have hrt : r ≤ ‖x t - xStar‖ := not_lt.mp hnot
    let φ : ℝ → ℝ := fun s ↦ ‖x s - xStar‖
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
      (hx_cont.mono Set.Icc_subset_Ici_self).sub continuousOn_const |>.norm
    let S : Set ℝ := {s ∈ Set.Icc 0 t | r ≤ φ s}
    have hS_closed : IsClosed S := hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S :=
      hS_closed.csInf_mem ⟨t, ⟨⟨ht, le_rfl⟩, hrt⟩⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
      have hr0 : r ≤ φ 0 := h0 ▸ ht₁_mem.2
      dsimp [φ] at hr0
      linarith
    have hlt_left : ∀ s ∈ Set.Ico 0 t₁, φ s < r := fun s hs ↦ by
      by_contra hge
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hge⟩)
    have hle_t₁ : φ t₁ ≤ r := by
      have hcont : ContinuousWithinAt φ (Set.Ico 0 t₁) t₁ :=
        (hφ_cont t₁ ht₁_mem.1).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩
      have hne : (𝓝[Set.Ico 0 t₁] t₁).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]
        infer_instance
      exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_left s hs).le)
    have hxt₁_sph : x t₁ ∈ Metric.sphere xStar r := by
      rw [Metric.mem_sphere, dist_eq_norm]
      exact le_antisymm hle_t₁ ht₁_mem.2
    have hm_le : m ≤ V (x t₁) := hy₀_min hxt₁_sph
    have hsub_D : ∀ s ∈ Set.Icc 0 t₁, x s ∈ D := fun s hs ↦ by
      refine hr_closed (Metric.mem_closedBall.mpr ?_)
      rw [dist_eq_norm]
      rcases hs.2.eq_or_lt with rfl | hlt
      · exact hle_t₁
      · exact (hlt_left s ⟨hs.1, hlt⟩).le
    have hW_cont : ContinuousOn (fun s ↦ V (x s)) (Set.Icc 0 t₁) :=
      hV_cont.comp
        (hx_cont.mono ((Set.Icc_subset_Icc_right ht₁_mem.1.2).trans Set.Icc_subset_Ici_self))
        hsub_D
    have hW_deriv : ∀ s ∈ Set.Ico 0 t₁,
        HasDerivWithinAt (fun u ↦ V (x u)) (V' (x s) (f (x s))) (Set.Ici s) s := fun s hs ↦
      (hV_deriv (x s) (hsub_D s (Set.Ico_subset_Icc_self hs))).comp_hasDerivWithinAt s
        ((hx_deriv s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1))
    have hW_nonpos : ∀ s ∈ Set.Ico 0 t₁, V' (x s) (f (x s)) ≤ -0 * V (x s) := fun s hs ↦ by
      rw [neg_zero, zero_mul]
      by_cases hxs : x s = xStar
      · rw [hxs, hxStar_eq, map_zero]
      · exact (hVd_neg (x s) (hsub_D s (Set.Ico_subset_Icc_self hs)) hxs).le
    have hW_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      hW_cont hW_deriv hW_nonpos ⟨ht₁_mem.1.1, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hW_le
    have hV0_lt : V (x 0) < m := by
      have hdist0 : dist (x 0) xStar < δ₁ := by
        rw [dist_eq_norm]
        exact hx0.trans_le (min_le_left δ₁ (r / 2))
      have hV0 := hVδ₁ hdist0
      rw [Real.dist_eq, hV_zero, sub_zero] at hV0
      exact (abs_lt.mp hV0).2
    linarith
  intro t ht
  have hxt_r : ‖x t - xStar‖ < r := hball t ht
  exact ⟨hr_closed (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hxt_r.le)),
    hxt_r.trans_le (min_le_left ε r₁)⟩

/-- **Lyapunov direct method on open subsets of `EuclideanSpace ℝ (Fin 6)`**: if `V` is
continuously differentiable and positive definite around an equilibrium `xStar ∈ D` of `x' = f(x)`
with strictly negative orbital derivative `V'(x)(f(x)) < 0` on `D \ {xStar}`, then `xStar` is both
Lyapunov stable and locally asymptotically attractive. -/
theorem lyapunov_asymptotic_stability
    {D : Set (EuclideanSpace ℝ (Fin 6))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)}
    {xStar : EuclideanSpace ℝ (Fin 6)} (hxStar : xStar ∈ D) (hxStar_eq : f xStar = 0)
    {V : EuclideanSpace ℝ (Fin 6) → ℝ}
    {V' : EuclideanSpace ℝ (Fin 6) → (EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ)}
    (hV_cont : ContinuousOn V D) (hV_deriv : ∀ x ∈ D, HasFDerivAt V (V' x) x)
    (hVd_cont : ContinuousOn (fun x ↦ V' x (f x)) D)
    (hV_zero : V xStar = 0)
    (hV_pos : ∀ x ∈ D, x ≠ xStar → 0 < V x)
    (hVd_neg : ∀ x ∈ D, x ≠ xStar → V' x (f x) < 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 6),
      ContinuousOn x (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
      ‖x 0 - xStar‖ < δ → ∀ t ≥ (0 : ℝ), x t ∈ D ∧ ‖x t - xStar‖ < ε) ∧
    (∃ δ₀ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 6),
      ContinuousOn x (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
      ‖x 0 - xStar‖ < δ₀ → Filter.Tendsto x Filter.atTop (𝓝 xStar)) := by
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.isOpen_iff.mp hD xStar hxStar
  let r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hr₁_closed : Metric.closedBall xStar r₁ ⊆ D :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hr₀_ball
  have hstab := lyapunov_stability_part hxStar hxStar_eq hV_cont hV_deriv hV_zero hV_pos hVd_neg
    hr₁ hr₁_closed
  refine ⟨hstab, ?_⟩
  obtain ⟨δ₀, hδ₀, hstay⟩ := hstab r₁ hr₁
  refine ⟨δ₀, hδ₀, fun x hx_cont hx_deriv hx0 ↦ ?_⟩
  have hx_in : ∀ t ≥ (0 : ℝ), x t ∈ D ∧ ‖x t - xStar‖ < r₁ := hstay x hx_cont hx_deriv hx0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hstab_η⟩ := hstab (min ε r₁) (lt_min hε hr₁)
  by_cases hex : ∃ T ≥ (0 : ℝ), ‖x T - xStar‖ < η
  · obtain ⟨T, hT, hxT⟩ := hex
    refine ⟨T, fun t ht ↦ ?_⟩
    let y : ℝ → EuclideanSpace ℝ (Fin 6) := fun s ↦ x (T + s)
    have hy_cont : ContinuousOn y (Set.Ici 0) :=
      hx_cont.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦ add_nonneg hT hs
    have hy_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (f (y s)) (Set.Ici 0) s := by
      intro s hs
      have hsft : HasDerivWithinAt (fun r : ℝ ↦ T + r) 1 (Set.Ici 0) s :=
        ((hasDerivAt_id s).const_add T).hasDerivWithinAt
      simpa only [y, Function.comp_def, one_smul] using
        (hx_deriv (T + s) (add_nonneg hT hs)).scomp s hsft fun r hr ↦ add_nonneg hT hr
    have hy0 : ‖y 0 - xStar‖ < η := by simpa [y] using hxT
    have hy_bound := (hstab_η y hy_cont hy_deriv hy0 (t - T) (sub_nonneg.mpr ht)).2
    rw [dist_eq_norm, show x t = y (t - T) by simp [y, add_sub_cancel]]
    exact hy_bound.trans_le (min_le_left ε r₁)
  · exfalso
    push Not at hex
    let A : Set (EuclideanSpace ℝ (Fin 6)) :=
      Metric.closedBall xStar r₁ ∩ (Metric.ball xStar η)ᶜ
    have hA_compact : IsCompact A :=
      (isCompact_closedBall xStar r₁).inter_right Metric.isOpen_ball.isClosed_compl
    have hA_sub_D : A ⊆ D := inter_subset_left.trans hr₁_closed
    have hxA : ∀ t ≥ (0 : ℝ), x t ∈ A := fun t ht ↦
      ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hx_in t ht).2.le),
        fun hmem ↦ (hex t ht).not_gt (by simpa [Metric.mem_ball, dist_eq_norm] using hmem)⟩
    obtain ⟨y₁, hy₁_mem, hy₁_max⟩ :=
      hA_compact.exists_isMaxOn ⟨x 0, hxA 0 le_rfl⟩ (hVd_cont.mono hA_sub_D)
    have hy₁_ne : y₁ ≠ xStar := fun heq ↦ by
      have hnot : y₁ ∉ Metric.ball xStar η := hy₁_mem.2
      rw [heq] at hnot
      exact hnot (Metric.mem_ball_self hη)
    have hy₁_neg : V' y₁ (f y₁) < 0 := hVd_neg y₁ (hA_sub_D hy₁_mem) hy₁_ne
    let c : ℝ := -(V' y₁ (f y₁))
    have hc : 0 < c := neg_pos.mpr hy₁_neg
    let g : ℝ → ℝ := fun t ↦ V (x t) + c * t
    have hg_cont : ContinuousOn g (Set.Ici 0) :=
      (hV_cont.comp hx_cont fun t ht ↦ (hx_in t ht).1).add
        (continuousOn_const.mul continuousOn_id)
    have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt g (V' (x t) (f (x t)) + c) (Set.Ici t) t := fun t ht ↦ by
      have hVx : HasDerivWithinAt (fun s ↦ V (x s)) (V' (x t) (f (x t))) (Set.Ici t) t :=
        (hV_deriv (x t) (hx_in t ht).1).comp_hasDerivWithinAt t
          ((hx_deriv t ht).mono (Set.Ici_subset_Ici.mpr ht))
      have hct : HasDerivWithinAt (fun s : ℝ ↦ c * s) c (Set.Ici t) t := by
        simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
      exact hVx.add hct
    have hg_nonpos : ∀ t ∈ Set.Ici (0 : ℝ), V' (x t) (f (x t)) + c ≤ -0 * g t := fun t ht ↦ by
      rw [neg_zero, zero_mul]
      have hmax : V' (x t) (f (x t)) ≤ V' y₁ (f y₁) := hy₁_max (hxA t ht)
      dsimp [c]
      linarith
    have hV0_nonneg : 0 ≤ V (x 0) := by
      by_cases h0 : x 0 = xStar
      · rw [h0, hV_zero]
      · exact (hV_pos (x 0) (hx_in 0 le_rfl).1 h0).le
    let t : ℝ := (V (x 0) + 1) / c
    have ht : 0 ≤ t := by positivity
    have hg_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hg_cont hg_deriv hg_nonpos ht
    simp only [g, sub_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, mul_zero, add_zero] at hg_le
    have hVt_nonneg : 0 ≤ V (x t) := by
      by_cases hxt : x t = xStar
      · rw [hxt, hV_zero]
      · exact (hV_pos (x t) (hx_in t ht).1 hxt).le
    have hct : c * t = V (x 0) + 1 := mul_div_cancel₀ _ hc.ne'
    linarith

end LyapunovDirectMethod

/-! ### 4. Reduced Lyapunov Decay and Global Asymptotic Stability on `feasibleRegion p` -/

section GlobalStability

private lemma lyapunovReduced_exp_decay_from {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) (hk₂ : p.k₂ = 1)
    (hre : effectiveReproductionNumberDFE p < 1) {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (controlledField p (x t)) (Set.Ici 0) t)
    (hx_feas : ∀ t ≥ (0 : ℝ), x t ∈ feasibleRegion p)
    (hx_imm : ∀ t ≥ T₀, dfeImmune p ≤ x t 0) :
    let w : ℝ :=
      (p.β + p.μ + p.η * (1 + p.k₁)) * (1 + effectiveReproductionNumberDFE p) / (2 * p.β)
    let κ : ℝ :=
      min ((p.β + p.μ + p.η * (1 + p.k₁)) * (1 - effectiveReproductionNumberDFE p) / 2)
        ((p.μ + p.γ + p.α * (1 + p.k₂)) * (1 - effectiveReproductionNumberDFE p) /
          (1 + effectiveReproductionNumberDFE p))
    0 < w ∧ 0 < κ ∧ ∀ t ≥ T₀,
      lyapunovReduced w (x t) ≤ lyapunovReduced w (x T₀) * Real.exp (-κ * (t - T₀)) := by
  have hβ := bio_β hp
  have hθ := bio_θ hp
  have hμ := bio_μ hp
  have hυ := bio_υ hp
  have hA := bio_latentOut_pos hp
  have hB := bio_infOut_pos hp
  have hre_pos := bio_reDFE_pos hp
  let μ₁ : ℝ := p.β + p.μ + p.η * (1 + p.k₁)
  let μ₀ : ℝ := p.μ + p.γ + p.α * (1 + p.k₂)
  let R : ℝ := effectiveReproductionNumberDFE p
  let w : ℝ := μ₁ * (1 + R) / (2 * p.β)
  have hw_pos : 0 < w := by dsimp [w, μ₁, R]; positivity
  let κ : ℝ := min (μ₁ * (1 - R) / 2) (μ₀ * (1 - R) / (1 + R))
  have hκ_pos : 0 < κ := by
    have h1 : 0 < μ₁ * (1 - R) / 2 := by dsimp [μ₁, R]; linarith [mul_pos hA (sub_pos.mpr hre)]
    have h2 : 0 < μ₀ * (1 - R) / (1 + R) := by
      dsimp [μ₀, R]
      exact div_pos (mul_pos hB (sub_pos.mpr hre)) (by linarith)
    exact lt_min h1 h2
  refine ⟨hw_pos, hκ_pos, fun t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ lyapunovReduced w (x s)
  let V' : ℝ → ℝ := fun s ↦ controlledField p (x s) 2 + w * controlledField p (x s) 3
  have hV_cont : ContinuousOn V (Set.Ici T₀) :=
    (continuous_lyapunovReduced w).comp_continuousOn
      (hx_cont.mono (Set.Ici_subset_Ici.mpr hT₀))
  have hV_deriv : ∀ s ∈ Set.Ici T₀, HasDerivWithinAt V (V' s) (Set.Ici s) s := by
    intro s hs
    have hs0 : 0 ≤ s := hT₀.trans hs
    have hd2_0 : HasDerivWithinAt (fun u ↦ x u 2) (controlledField p (x s) 2) (Set.Ici 0) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).hasFDerivAt.comp_hasDerivWithinAt s
        (hx_deriv s hs0)
    have hd3_0 : HasDerivWithinAt (fun u ↦ x u 3) (controlledField p (x s) 3) (Set.Ici 0) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)).hasFDerivAt.comp_hasDerivWithinAt s
        (hx_deriv s hs0)
    have hd2 : HasDerivWithinAt (fun u ↦ x u 2) (controlledField p (x s) 2) (Set.Ici s) s :=
      hd2_0.mono (Set.Ici_subset_Ici.mpr hs0)
    have hd3 : HasDerivWithinAt (fun u ↦ x u 3) (controlledField p (x s) 3) (Set.Ici s) s :=
      hd3_0.mono (Set.Ici_subset_Ici.mpr hs0)
    have hV_eq : V = fun u ↦ x u 2 + w * x u 3 := by
      ext u
      exact lyapunovReduced_apply w (x u)
    rw [hV_eq]
    exact hd2.add (hd3.const_mul w)
  have hS0_rel : dfeImmune p + dfeSusceptible p = p.σ / p.μ := by
    rw [← diseaseFreeEquilibrium_zero p, ← diseaseFreeEquilibrium_one p,
      ← totalPop_diseaseFreeEquilibrium hμ.ne' (add_pos hμ hυ).ne', totalPop_eq_add,
      diseaseFreeEquilibrium_two, diseaseFreeEquilibrium_three, diseaseFreeEquilibrium_four,
      diseaseFreeEquilibrium_five]
    ring
  have hθS0 : p.θ * dfeSusceptible p = μ₁ * μ₀ * R / p.β := by
    dsimp [R, μ₁, μ₀]
    rw [effectiveReproductionNumberDFE_def, effectiveReproductionNumber_def,
      mul_div_cancel₀ _ (mul_pos hA hB).ne', mul_assoc, mul_div_cancel_left₀ _ hβ.ne']
  have hwβ : w * p.β = μ₁ * (1 + R) / 2 := by
    dsimp [w]
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hwμ₀ : w * μ₀ = μ₁ * μ₀ * (1 + R) / (2 * p.β) := by
    dsimp [w]
    ring
  have hV_dec : ∀ s ∈ Set.Ici T₀, V' s ≤ -κ * V s := by
    intro s hs
    have hs0 : 0 ≤ s := hT₀.trans hs
    obtain ⟨hnonneg, htot⟩ := (mem_feasibleRegion_iff).mp (hx_feas s hs0)
    have hQ0 : dfeImmune p ≤ x s 0 := hx_imm s hs
    have htot_add : x s 0 + x s 1 + x s 2 + x s 3 + x s 4 + x s 5 ≤ p.σ / p.μ := by
      rwa [← totalPop_eq_add]
    have hS_le : x s 1 ≤ dfeSusceptible p := by
      have h2 := hnonneg 2
      have h3 := hnonneg 3
      have h4 := hnonneg 4
      have h5 := hnonneg 5
      linarith
    have hI_nn : 0 ≤ x s 3 := hnonneg 3
    have hL_nn : 0 ≤ x s 2 := hnonneg 2
    have hθSI : p.θ * x s 1 * x s 3 ≤ p.θ * dfeSusceptible p * x s 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le hθ.le) hI_nn
    have hL_coeff : w * p.β - μ₁ = -(μ₁ * (1 - R) / 2) := by
      rw [hwβ]
      ring
    have hI_coeff : p.θ * dfeSusceptible p - w * μ₀ = -(μ₁ * μ₀ * (1 - R) / (2 * p.β)) := by
      rw [hθS0, hwμ₀]
      ring
    have hμ₁_eq : μ₁ = p.β + p.μ + p.η * (1 + p.k₁) := rfl
    have hμ₀_eq : μ₀ = p.μ + p.γ + p.α * (1 + p.k₂) := rfl
    have hV's : V' s ≤ -(μ₁ * (1 - R) / 2) * x s 2 - (μ₁ * μ₀ * (1 - R) / (2 * p.β)) * x s 3 := by
      calc V' s = controlledField p (x s) 2 + w * controlledField p (x s) 3 := rfl
        _ = (p.θ * x s 1 * x s 3 - μ₁ * x s 2) +
              w * (p.β * x s 2 + p.θ * x s 1 * (1 - 1) - μ₀ * x s 3) := by
            rw [hμ₁_eq, hμ₀_eq, controlledField_two, controlledField_three, hk₂]
        _ = p.θ * x s 1 * x s 3 + (w * p.β - μ₁) * x s 2 - w * μ₀ * x s 3 := by ring
        _ ≤ p.θ * dfeSusceptible p * x s 3 + (w * p.β - μ₁) * x s 2 - w * μ₀ * x s 3 := by
            linarith
        _ = (w * p.β - μ₁) * x s 2 + (p.θ * dfeSusceptible p - w * μ₀) * x s 3 := by ring
        _ = -(μ₁ * (1 - R) / 2) * x s 2 - (μ₁ * μ₀ * (1 - R) / (2 * p.β)) * x s 3 := by
            rw [hL_coeff, hI_coeff]
            ring
    have hκL : κ ≤ μ₁ * (1 - R) / 2 := min_le_left _ _
    have hκI : κ * w ≤ μ₁ * μ₀ * (1 - R) / (2 * p.β) := by
      have h1 : κ ≤ μ₀ * (1 - R) / (1 + R) := min_le_right _ _
      have h2 : (μ₀ * (1 - R) / (1 + R)) * w = μ₁ * μ₀ * (1 - R) / (2 * p.β) := by
        dsimp [w]
        have h1R : 1 + R ≠ 0 := by linarith
        rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1R (by positivity)) (by positivity)]
        ring
      calc κ * w ≤ (μ₀ * (1 - R) / (1 + R)) * w := mul_le_mul_of_nonneg_right h1 hw_pos.le
        _ = μ₁ * μ₀ * (1 - R) / (2 * p.β) := h2
    have hL_bound : -(μ₁ * (1 - R) / 2) * x s 2 ≤ -κ * x s 2 :=
      mul_le_mul_of_nonneg_right (neg_le_neg hκL) hL_nn
    have hI_bound : -(μ₁ * μ₀ * (1 - R) / (2 * p.β)) * x s 3 ≤ -(κ * w) * x s 3 :=
      mul_le_mul_of_nonneg_right (neg_le_neg hκI) hI_nn
    have hV_eq : V s = x s 2 + w * x s 3 := lyapunovReduced_apply w (x s)
    calc V' s ≤ -(μ₁ * (1 - R) / 2) * x s 2 - (μ₁ * μ₀ * (1 - R) / (2 * p.β)) * x s 3 := hV's
      _ ≤ -κ * x s 2 - (κ * w) * x s 3 := sub_le_sub hL_bound (by linarith)
      _ = -κ * V s := by rw [hV_eq]; ring
  exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_dec ht

/-- Exponential decay of the reduced Lyapunov functional `lyapunovReduced w (x t)` along feasible
trajectories once passive immunity satisfies `dfeImmune p ≤ x t 0`. -/
theorem lyapunovReduced_exp_decay_of_immune_ge {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) (hk₂ : p.k₂ = 1)
    (hre : effectiveReproductionNumberDFE p < 1) :
    let w : ℝ :=
      (p.β + p.μ + p.η * (1 + p.k₁)) * (1 + effectiveReproductionNumberDFE p) / (2 * p.β)
    0 < w ∧ ∃ κ > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 6), ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (controlledField p (x t)) (Set.Ici 0) t) →
        (∀ t ≥ (0 : ℝ), x t ∈ feasibleRegion p ∧ dfeImmune p ≤ x t 0) →
        ∀ t ≥ (0 : ℝ), lyapunovReduced w (x t) ≤ lyapunovReduced w (x 0) * Real.exp (-κ * t) := by
  dsimp only
  let w : ℝ :=
    (p.β + p.μ + p.η * (1 + p.k₁)) * (1 + effectiveReproductionNumberDFE p) / (2 * p.β)
  let κ : ℝ :=
    min ((p.β + p.μ + p.η * (1 + p.k₁)) * (1 - effectiveReproductionNumberDFE p) / 2)
      ((p.μ + p.γ + p.α * (1 + p.k₂)) * (1 - effectiveReproductionNumberDFE p) /
        (1 + effectiveReproductionNumberDFE p))
  have hβ := bio_β hp
  have hA := bio_latentOut_pos hp
  have hB := bio_infOut_pos hp
  have hre_pos := bio_reDFE_pos hp
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hκ_pos : 0 < κ := by
    have h1 : 0 < (p.β + p.μ + p.η * (1 + p.k₁)) * (1 - effectiveReproductionNumberDFE p) / 2 :=
      by linarith [mul_pos hA (sub_pos.mpr hre)]
    have h2 : 0 < (p.μ + p.γ + p.α * (1 + p.k₂)) * (1 - effectiveReproductionNumberDFE p) /
        (1 + effectiveReproductionNumberDFE p) :=
      div_pos (mul_pos hB (sub_pos.mpr hre)) (by linarith)
    exact lt_min h1 h2
  refine ⟨hw_pos, κ, hκ_pos, fun x hx_cont hx_deriv hx_cond t ht ↦ ?_⟩
  have hdec := (lyapunovReduced_exp_decay_from hp hk₂ hre le_rfl hx_cont hx_deriv
    (fun s hs ↦ (hx_cond s hs).1) (fun s hs ↦ (hx_cond s hs).2)).2.2 t ht
  simpa only [sub_zero] using hdec

private lemma tendsto_zero_of_inhomog_linear_decay {u g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (g t - a * u t) (Set.Ici 0) t)
    (hg_tendsto : Filter.Tendsto g Filter.atTop (𝓝 0)) :
    Filter.Tendsto u Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg_tendsto ((a * ε) / 4) (by positivity)
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
  have hg_bound : ∀ s ≥ T, |g s| ≤ (a * ε) / 4 := fun s hs ↦ by
    simpa [Real.dist_eq] using (hT₀ s ((le_max_left T₀ 0).trans hs)).le
  have hexp_lim : Filter.Tendsto (fun t : ℝ ↦ |u T| * Real.exp (-a * (t - T)))
      Filter.atTop (𝓝 0) := by
    have harg : Filter.Tendsto (fun t : ℝ ↦ -(a * (t - T))) Filter.atTop Filter.atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop ha)
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-a * (t - T))) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 4) (by positivity)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left T T₁).trans ht
  have htT₁ : T₁ ≤ t := (le_max_right T T₁).trans ht
  have hup := ODE.le_affine_exp_of_hasDerivWithinAt_le (V := u) (V' := fun s ↦ g s - a * u s)
    (a := T) (μ := a) (c := (a * ε) / 4) ha
    (hu_cont.mono (Set.Ici_subset_Ici.mpr hT_nonneg))
    (fun s (hs : T ≤ s) ↦
      (hu_deriv s (hT_nonneg.trans hs)).mono (Set.Ici_subset_Ici.mpr (hT_nonneg.trans hs)))
    (fun s hs ↦ by linarith [(abs_le.mp (hg_bound s hs)).2]) htT
  have hdn := ODE.le_affine_exp_of_hasDerivWithinAt_le (V := fun s ↦ -u s)
    (V' := fun s ↦ -g s - a * (-u s)) (a := T) (μ := a) (c := (a * ε) / 4) ha
    (hu_cont.mono (Set.Ici_subset_Ici.mpr hT_nonneg)).neg
    (fun s (hs : T ≤ s) ↦ ((hu_deriv s (hT_nonneg.trans hs)).neg.congr_deriv (by ring)).mono
      (Set.Ici_subset_Ici.mpr (hT_nonneg.trans hs)))
    (fun s hs ↦ by linarith [(abs_le.mp (hg_bound s hs)).1]) htT
  have hexp_pos : 0 < Real.exp (-a * (t - T)) := Real.exp_pos _
  have hexp_le_one : Real.exp (-a * (t - T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr htT])
  have hc_div : ((a * ε) / 4) / a * (1 - Real.exp (-a * (t - T))) ≤ ε / 4 := by
    have h1 : ((a * ε) / 4) / a = ε / 4 := by
      rw [div_eq_div_iff ha.ne' (by norm_num)]
      ring
    rw [h1]
    nlinarith
  have hM_small : |u T| * Real.exp (-a * (t - T)) < ε / 4 := by
    simpa only [Real.dist_eq, sub_zero, abs_mul, abs_abs, abs_of_pos hexp_pos] using hT₁ t htT₁
  have hu_up : u t < ε / 2 := by
    have h1 : u T * Real.exp (-a * (t - T)) ≤ |u T| * Real.exp (-a * (t - T)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hexp_pos.le
    linarith
  have hu_dn : -(ε / 2) < u t := by
    have h1 : -u T * Real.exp (-a * (t - T)) ≤ |u T| * Real.exp (-a * (t - T)) :=
      mul_le_mul_of_nonneg_right (neg_le_abs _) hexp_pos.le
    linarith
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Global asymptotic stability of `diseaseFreeEquilibrium p` on `feasibleRegion p`**: under
biological parameters with `p.k₂ = 1` and `effectiveReproductionNumberDFE p < 1`, every forward
trajectory remaining in `feasibleRegion p` converges to `diseaseFreeEquilibrium p` across all six
compartments, and `diseaseFreeEquilibrium p` is Lyapunov stable on `feasibleRegion p`. -/
theorem globalAsymptoticStability_dfe_on_feasibleRegion {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) (hk₂ : p.k₂ = 1)
    (hre : effectiveReproductionNumberDFE p < 1) :
    (∀ x : ℝ → EuclideanSpace ℝ (Fin 6), ContinuousOn x (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (controlledField p (x t)) (Set.Ici 0) t) →
      (∀ t ≥ (0 : ℝ), x t ∈ feasibleRegion p) →
      Filter.Tendsto x Filter.atTop (𝓝 (diseaseFreeEquilibrium p))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 6),
      ContinuousOn x (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (controlledField p (x t)) (Set.Ici 0) t) →
      (∀ t ≥ (0 : ℝ), x t ∈ feasibleRegion p) →
      ‖x 0 - diseaseFreeEquilibrium p‖ < δ →
      ∀ t ≥ (0 : ℝ), ‖x t - diseaseFreeEquilibrium p‖ < ε) := by
  have hυ := bio_υ hp
  have hμ := bio_μ hp
  have hθ := bio_θ hp
  have hβ := bio_β hp
  have hω := bio_ω hp
  have hδ := bio_δ hp
  have hA := bio_latentOut_pos hp
  have hB := bio_infOut_pos hp
  have hre_pos := bio_reDFE_pos hp
  refine ⟨fun x hx_cont hx_deriv hx_feas ↦ ?_, fun ε hε ↦ ?_⟩
  · have hcoord_cont : ∀ i : Fin 6, ContinuousOn (fun t ↦ x t i) (Set.Ici 0) :=
      fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx_cont
    have hcoord_deriv : ∀ (i : Fin 6) (t : ℝ), t ∈ Set.Ici (0 : ℝ) →
        HasDerivWithinAt (fun s ↦ x s i) (controlledField p (x t) i) (Set.Ici 0) t :=
      fun i t ht ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hx_deriv t ht)
    have hQ_eq : ∀ t ≥ (0 : ℝ),
        x t 0 - dfeImmune p = (x 0 0 - dfeImmune p) * Real.exp (-(p.μ + p.υ) * t) := by
      intro t ht
      let aQ : ℝ := p.υ + p.μ
      let Q₀ : ℝ := dfeImmune p
      let uQ : ℝ → ℝ := fun s ↦ (x s 0 - Q₀) * Real.exp (aQ * s)
      have haQ_Q0 : aQ * Q₀ = p.f * p.σ := by
        dsimp [aQ, Q₀]
        rw [dfeImmune_def, add_comm p.υ p.μ, mul_div_cancel₀ _ (add_pos hμ hυ).ne']
      have huQ_cont : ContinuousOn uQ (Set.Ici 0) :=
        ((hcoord_cont 0).sub continuousOn_const).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
      have huQ_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt uQ 0 (Set.Ici s) s := by
        intro s hs
        have hd1 : HasDerivWithinAt (fun r ↦ x r 0 - Q₀)
            (p.f * p.σ - aQ * x s 0) (Set.Ici s) s := by
          simpa [aQ, controlledField_zero] using
            ((hcoord_deriv 0 s hs).sub_const Q₀).mono (Set.Ici_subset_Ici.mpr hs)
        have hd2 : HasDerivWithinAt (fun r ↦ Real.exp (aQ * r))
            (aQ * Real.exp (aQ * s)) (Set.Ici s) s :=
          (((hasDerivAt_id s).const_mul aQ).exp.hasDerivWithinAt).congr_deriv (by simp [mul_comm])
        refine (hd1.mul hd2).congr_deriv ?_
        calc (p.f * p.σ - aQ * x s 0) * Real.exp (aQ * s) +
              (x s 0 - Q₀) * (aQ * Real.exp (aQ * s))
            = (p.f * p.σ - aQ * Q₀) * Real.exp (aQ * s) := by ring
          _ = 0 := by rw [haQ_Q0, sub_self, zero_mul]
      have hle1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
        huQ_cont huQ_deriv (fun _ _ ↦ by simp) ht
      have hle2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ -uQ s)
        (V' := fun _ ↦ 0) (lam := 0)
        huQ_cont.neg (fun s hs ↦ (huQ_deriv s hs).neg.congr_deriv (by simp))
        (fun _ _ ↦ by simp) ht
      simp only [sub_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at hle1 hle2
      have huQ_eq : uQ t = uQ 0 := le_antisymm hle1 (neg_le_neg_iff.mp hle2)
      dsimp [uQ, aQ] at huQ_eq
      rw [mul_zero, Real.exp_zero, mul_one] at huQ_eq
      calc x t 0 - dfeImmune p
          = ((x t 0 - dfeImmune p) * Real.exp ((p.υ + p.μ) * t)) *
              Real.exp (-(p.μ + p.υ) * t) := by
            rw [mul_assoc, ← Real.exp_add, show (p.υ + p.μ) * t + -(p.μ + p.υ) * t = 0 by ring,
              Real.exp_zero, mul_one]
        _ = (x 0 0 - dfeImmune p) * Real.exp (-(p.μ + p.υ) * t) := by rw [huQ_eq]
    have hQ_lim : Filter.Tendsto (fun t ↦ x t 0) Filter.atTop (𝓝 (dfeImmune p)) := by
      have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(p.μ + p.υ) * t))
          Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (add_pos hμ hυ)))
      have hsub' : Filter.Tendsto (fun t ↦ (x 0 0 - dfeImmune p) *
          Real.exp (-(p.μ + p.υ) * t)) Filter.atTop (𝓝 0) := by
        simpa [mul_zero] using hexp.const_mul (x 0 0 - dfeImmune p)
      have hsub0 : Filter.Tendsto (fun t ↦ x t 0 - dfeImmune p) Filter.atTop (𝓝 0) :=
        hsub'.congr' (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact (hQ_eq t ht).symm)
      simpa using hsub0.add_const (dfeImmune p)
    let μ₁ : ℝ := p.β + p.μ + p.η * (1 + p.k₁)
    let μ₀ : ℝ := p.μ + p.γ + p.α * (1 + p.k₂)
    let R : ℝ := effectiveReproductionNumberDFE p
    let w : ℝ := μ₁ * (1 + R) / (2 * p.β)
    have hw_pos : 0 < w := by dsimp [w, μ₁, R]; positivity
    let cI : ℝ := μ₁ * μ₀ * (1 - R) / (2 * p.β)
    have hcI_pos : 0 < cI := by
      dsimp [cI, μ₁, μ₀, R]
      exact div_pos (mul_pos (mul_pos hA hB) (sub_pos.mpr hre)) (by positivity)
    have hS_bound : ∀ t ≥ (0 : ℝ),
        x t 1 ≤ dfeSusceptible p + (dfeImmune p - x 0 0) * Real.exp (-(p.μ + p.υ) * t) := by
      intro t ht
      obtain ⟨hnonneg, htot⟩ := (mem_feasibleRegion_iff).mp (hx_feas t ht)
      have hS0_rel : dfeImmune p + dfeSusceptible p = p.σ / p.μ := by
        rw [← diseaseFreeEquilibrium_zero p, ← diseaseFreeEquilibrium_one p,
          ← totalPop_diseaseFreeEquilibrium hμ.ne' (add_pos hμ hυ).ne', totalPop_eq_add,
          diseaseFreeEquilibrium_two, diseaseFreeEquilibrium_three, diseaseFreeEquilibrium_four,
          diseaseFreeEquilibrium_five]
        ring
      have htot_add : x t 0 + x t 1 + x t 2 + x t 3 + x t 4 + x t 5 ≤ p.σ / p.μ := by
        rwa [← totalPop_eq_add]
      have h2 := hnonneg 2
      have h3 := hnonneg 3
      have h4 := hnonneg 4
      have h5 := hnonneg 5
      have hQt := hQ_eq t ht
      linarith
    have hgap_lim : Filter.Tendsto
        (fun t ↦ p.θ * (dfeImmune p - x 0 0) * Real.exp (-(p.μ + p.υ) * t))
        Filter.atTop (𝓝 0) := by
      have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(p.μ + p.υ) * t))
          Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (add_pos hμ hυ)))
      simpa [mul_zero] using hexp.const_mul (p.θ * (dfeImmune p - x 0 0))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hgap_lim (cI / 2) (half_pos hcI_pos)
    let T₀ : ℝ := max N₀ 0
    have hT₀_nonneg : 0 ≤ T₀ := le_max_right N₀ 0
    let κ : ℝ := min (μ₁ * (1 - R) / 2) ((cI / 2) / w)
    have hκ_pos : 0 < κ := by
      have h1 : 0 < μ₁ * (1 - R) / 2 := by dsimp [μ₁, R]; linarith [mul_pos hA (sub_pos.mpr hre)]
      exact lt_min h1 (div_pos (half_pos hcI_pos) hw_pos)
    have hV_exp : ∀ t ≥ T₀,
        lyapunovReduced w (x t) ≤ lyapunovReduced w (x T₀) * Real.exp (-κ * (t - T₀)) := by
      let V : ℝ → ℝ := fun s ↦ lyapunovReduced w (x s)
      let V' : ℝ → ℝ := fun s ↦ controlledField p (x s) 2 + w * controlledField p (x s) 3
      have hV_cont : ContinuousOn V (Set.Ici T₀) :=
        (continuous_lyapunovReduced w).comp_continuousOn
          (hx_cont.mono (Set.Ici_subset_Ici.mpr hT₀_nonneg))
      have hV_deriv : ∀ s ∈ Set.Ici T₀, HasDerivWithinAt V (V' s) (Set.Ici s) s := by
        intro s hs
        have hs0 : 0 ≤ s := hT₀_nonneg.trans hs
        have hd2_0 : HasDerivWithinAt (fun u ↦ x u 2) (controlledField p (x s) 2) (Set.Ici 0) s :=
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).hasFDerivAt.comp_hasDerivWithinAt s
            (hx_deriv s hs0)
        have hd3_0 : HasDerivWithinAt (fun u ↦ x u 3) (controlledField p (x s) 3) (Set.Ici 0) s :=
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)).hasFDerivAt.comp_hasDerivWithinAt s
            (hx_deriv s hs0)
        have hd2 : HasDerivWithinAt (fun u ↦ x u 2) (controlledField p (x s) 2) (Set.Ici s) s :=
          hd2_0.mono (Set.Ici_subset_Ici.mpr hs0)
        have hd3 : HasDerivWithinAt (fun u ↦ x u 3) (controlledField p (x s) 3) (Set.Ici s) s :=
          hd3_0.mono (Set.Ici_subset_Ici.mpr hs0)
        have hV_eq : V = fun u ↦ x u 2 + w * x u 3 := by
          ext u
          exact lyapunovReduced_apply w (x u)
        rw [hV_eq]
        exact hd2.add (hd3.const_mul w)
      have hθS0 : p.θ * dfeSusceptible p = μ₁ * μ₀ * R / p.β := by
        dsimp [R, μ₁, μ₀]
        rw [effectiveReproductionNumberDFE_def, effectiveReproductionNumber_def,
          mul_div_cancel₀ _ (mul_pos hA hB).ne', mul_assoc, mul_div_cancel_left₀ _ hβ.ne']
      have hwβ : w * p.β = μ₁ * (1 + R) / 2 := by
        dsimp [w]
        rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
        ring
      have hwμ₀ : w * μ₀ = μ₁ * μ₀ * (1 + R) / (2 * p.β) := by
        dsimp [w]
        ring
      have hV_dec : ∀ s ∈ Set.Ici T₀, V' s ≤ -κ * V s := by
        intro s hs
        have hs0 : 0 ≤ s := hT₀_nonneg.trans hs
        obtain ⟨hnonneg, _⟩ := (mem_feasibleRegion_iff).mp (hx_feas s hs0)
        have hL_nn : 0 ≤ x s 2 := hnonneg 2
        have hI_nn : 0 ≤ x s 3 := hnonneg 3
        have hgap_s : p.θ * (dfeImmune p - x 0 0) * Real.exp (-(p.μ + p.υ) * s) ≤ cI / 2 := by
          have hd := hN₀ s ((le_max_left N₀ 0).trans hs)
          rw [Real.dist_eq, sub_zero] at hd
          exact (le_abs_self _).trans hd.le
        have hθS_s : p.θ * x s 1 ≤ p.θ * dfeSusceptible p + cI / 2 := by
          have h1 := mul_le_mul_of_nonneg_left (hS_bound s hs0) hθ.le
          have h2 : p.θ * (dfeSusceptible p + (dfeImmune p - x 0 0) *
              Real.exp (-(p.μ + p.υ) * s)) =
              p.θ * dfeSusceptible p +
                p.θ * (dfeImmune p - x 0 0) * Real.exp (-(p.μ + p.υ) * s) := by ring
          linarith
        have hθSI : p.θ * x s 1 * x s 3 ≤ (p.θ * dfeSusceptible p + cI / 2) * x s 3 :=
          mul_le_mul_of_nonneg_right hθS_s hI_nn
        have hL_coeff : w * p.β - μ₁ = -(μ₁ * (1 - R) / 2) := by
          rw [hwβ]
          ring
        have hI_coeff : p.θ * dfeSusceptible p - w * μ₀ = -cI := by
          rw [hθS0, hwμ₀]
          dsimp [cI]
          ring
        have hμ₁_eq : μ₁ = p.β + p.μ + p.η * (1 + p.k₁) := rfl
        have hμ₀_eq : μ₀ = p.μ + p.γ + p.α * (1 + p.k₂) := rfl
        have hV's : V' s ≤ -(μ₁ * (1 - R) / 2) * x s 2 - (cI / 2) * x s 3 := by
          calc V' s = controlledField p (x s) 2 + w * controlledField p (x s) 3 := rfl
            _ = (p.θ * x s 1 * x s 3 - μ₁ * x s 2) +
                  w * (p.β * x s 2 + p.θ * x s 1 * (1 - 1) - μ₀ * x s 3) := by
                rw [hμ₁_eq, hμ₀_eq, controlledField_two, controlledField_three, hk₂]
            _ = p.θ * x s 1 * x s 3 + (w * p.β - μ₁) * x s 2 - w * μ₀ * x s 3 := by ring
            _ ≤ (p.θ * dfeSusceptible p + cI / 2) * x s 3 +
                  (w * p.β - μ₁) * x s 2 - w * μ₀ * x s 3 := by linarith
            _ = (w * p.β - μ₁) * x s 2 + (p.θ * dfeSusceptible p - w * μ₀ + cI / 2) * x s 3 := by
                ring
            _ = -(μ₁ * (1 - R) / 2) * x s 2 - (cI / 2) * x s 3 := by
                rw [hL_coeff, hI_coeff]; ring
        have hκL : κ ≤ μ₁ * (1 - R) / 2 := min_le_left _ _
        have hκI : κ * w ≤ cI / 2 := (le_div_iff₀ hw_pos).mp (min_le_right _ _)
        have hL_bound : -(μ₁ * (1 - R) / 2) * x s 2 ≤ -κ * x s 2 :=
          mul_le_mul_of_nonneg_right (neg_le_neg hκL) hL_nn
        have hI_bound : -(cI / 2) * x s 3 ≤ -(κ * w) * x s 3 :=
          mul_le_mul_of_nonneg_right (neg_le_neg hκI) hI_nn
        have hV_eq : V s = x s 2 + w * x s 3 := lyapunovReduced_apply w (x s)
        calc V' s ≤ -(μ₁ * (1 - R) / 2) * x s 2 - (cI / 2) * x s 3 := hV's
          _ ≤ -κ * x s 2 - (κ * w) * x s 3 := sub_le_sub hL_bound (by linarith)
          _ = -κ * V s := by rw [hV_eq]; ring
      exact fun t ht ↦ ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_dec ht
    have hV_lim : Filter.Tendsto (fun t ↦ lyapunovReduced w (x t)) Filter.atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun t ↦ lyapunovReduced w (x T₀) * Real.exp (-κ * (t - T₀)))
        ?_ ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        obtain ⟨hnonneg, _⟩ := (mem_feasibleRegion_iff).mp (hx_feas t ht)
        rw [lyapunovReduced_apply]
        exact add_nonneg (hnonneg 2) (mul_nonneg hw_pos.le (hnonneg 3))
      · filter_upwards [eventually_ge_atTop T₀] with t ht
        exact hV_exp t ht
      · have harg : Filter.Tendsto (fun t : ℝ ↦ -(κ * (t - T₀))) Filter.atTop Filter.atBot :=
          tendsto_neg_atTop_atBot.comp
            ((tendsto_atTop_add_const_right atTop (-T₀) tendsto_id).const_mul_atTop hκ_pos)
        have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-κ * (t - T₀)))
            Filter.atTop (𝓝 0) := by
          simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
        simpa [mul_zero] using hexp.const_mul (lyapunovReduced w (x T₀))
    have hL_lim : Filter.Tendsto (fun t ↦ x t 2) Filter.atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hV_lim
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact ((mem_feasibleRegion_iff).mp (hx_feas t ht)).1 2
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hI_nn := ((mem_feasibleRegion_iff).mp (hx_feas t ht)).1 3
        rw [lyapunovReduced_apply]
        linarith [mul_nonneg hw_pos.le hI_nn]
    have hI_lim : Filter.Tendsto (fun t ↦ x t 3) Filter.atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by simpa using hV_lim.const_mul w⁻¹)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact ((mem_feasibleRegion_iff).mp (hx_feas t ht)).1 3
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hL_nn := ((mem_feasibleRegion_iff).mp (hx_feas t ht)).1 2
        have hle : w * x t 3 ≤ x t 2 + w * x t 3 := by linarith
        calc x t 3 = w⁻¹ * (w * x t 3) := by rw [inv_mul_cancel_left₀ hw_pos.ne']
          _ ≤ w⁻¹ * (x t 2 + w * x t 3) := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hw_pos).le
          _ = w⁻¹ * lyapunovReduced w (x t) := by rw [lyapunovReduced_apply]
    have hT_lim : Filter.Tendsto (fun t ↦ x t 5) Filter.atTop (𝓝 0) := by
      let gT : ℝ → ℝ := fun t ↦ p.η * (1 + p.k₁) * x t 2 + p.α * (1 + p.k₂) * x t 3
      have hgT_lim : Filter.Tendsto gT Filter.atTop (𝓝 0) := by
        simpa [gT, mul_zero, add_zero] using
          (hL_lim.const_mul (p.η * (1 + p.k₁))).add (hI_lim.const_mul (p.α * (1 + p.k₂)))
      refine tendsto_zero_of_inhomog_linear_decay (add_pos hμ hω) (hcoord_cont 5) ?_ hgT_lim
      intro t ht
      refine (hcoord_deriv 5 t ht).congr_deriv ?_
      rw [controlledField_five]
    have hR_lim : Filter.Tendsto (fun t ↦ x t 4) Filter.atTop (𝓝 0) := by
      let gR : ℝ → ℝ := fun t ↦ p.ω * x t 5
      have hgR_lim : Filter.Tendsto gR Filter.atTop (𝓝 0) := by
        simpa [gR, mul_zero] using hT_lim.const_mul p.ω
      refine tendsto_zero_of_inhomog_linear_decay (add_pos hμ hδ) (hcoord_cont 4) ?_ hgR_lim
      intro t ht
      refine (hcoord_deriv 4 t ht).congr_deriv ?_
      rw [controlledField_four]
    have hS_lim : Filter.Tendsto (fun t ↦ x t 1) Filter.atTop (𝓝 (dfeSusceptible p)) := by
      let uS : ℝ → ℝ := fun t ↦ x t 1 - dfeSusceptible p
      let gS : ℝ → ℝ := fun t ↦
        p.υ * (x t 0 - dfeImmune p) + p.δ * x t 4 - p.θ * x t 1 * x t 3
      have hSI_lim : Filter.Tendsto (fun t ↦ p.θ * x t 1 * x t 3) Filter.atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine squeeze_zero' (g := fun t ↦ (p.θ * (p.σ / p.μ)) * ‖x t 3‖)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          obtain ⟨hnonneg, htot⟩ := (mem_feasibleRegion_iff).mp (hx_feas t ht)
          have hS_nn : 0 ≤ x t 1 := hnonneg 1
          have hS_le : x t 1 ≤ p.σ / p.μ := by
            have h0 := hnonneg 0
            have h2 := hnonneg 2
            have h3 := hnonneg 3
            have h4 := hnonneg 4
            have h5 := hnonneg 5
            rw [totalPop_eq_add] at htot
            linarith
          have hI_nn : 0 ≤ x t 3 := hnonneg 3
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc p.θ * x t 1 * x t 3 ≤ p.θ * (p.σ / p.μ) * x t 3 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le hθ.le) hI_nn
            _ = (p.θ * (p.σ / p.μ)) * ‖x t 3‖ := by
                rw [Real.norm_eq_abs, abs_of_nonneg hI_nn]
        · simpa [mul_zero] using hI_lim.norm.const_mul (p.θ * (p.σ / p.μ))
      have hgS_lim : Filter.Tendsto gS Filter.atTop (𝓝 0) := by
        have hQ_sub : Filter.Tendsto (fun t ↦ x t 0 - dfeImmune p) Filter.atTop (𝓝 0) := by
          simpa [sub_self] using hQ_lim.sub_const (dfeImmune p)
        simpa [gS, mul_zero, add_zero, sub_zero] using
          ((hQ_sub.const_mul p.υ).add (hR_lim.const_mul p.δ)).sub hSI_lim
      have hS0_id : p.υ * dfeImmune p + (1 - p.f) * p.σ - p.μ * dfeSusceptible p = 0 := by
        rw [dfeImmune_def, dfeSusceptible_def]
        field_simp [hμ.ne', (add_pos hμ hυ).ne']
        ring
      have huS_lim : Filter.Tendsto uS Filter.atTop (𝓝 0) := by
        refine tendsto_zero_of_inhomog_linear_decay hμ ((hcoord_cont 1).sub continuousOn_const)
          ?_ hgS_lim
        intro t ht
        refine ((hcoord_deriv 1 t ht).sub_const (dfeSusceptible p)).congr_deriv ?_
        rw [controlledField_one, hk₂]
        dsimp [gS, uS]
        linear_combination hS0_id
      simpa [uS] using huS_lim.add_const (dfeSusceptible p)
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm
    have hpi_lim : Filter.Tendsto (fun t ↦ (x t).ofLp)
        Filter.atTop (𝓝 (diseaseFreeEquilibrium p).ofLp) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simpa [diseaseFreeEquilibrium_zero] using hQ_lim
      · simpa [diseaseFreeEquilibrium_one] using hS_lim
      · simpa [diseaseFreeEquilibrium_two] using hL_lim
      · simpa [diseaseFreeEquilibrium_three] using hI_lim
      · simpa [diseaseFreeEquilibrium_four] using hR_lim
      · simpa [diseaseFreeEquilibrium_five] using hT_lim
    exact (e.continuous.continuousAt.tendsto.comp hpi_lim)
  · obtain ⟨δ, hδ, _, _, _, _, hdecay⟩ := dfe_localExpStability hp hk₂ hre hε
    exact ⟨δ, hδ.1, fun x hx_cont hx_deriv _ hx0 t ht ↦
      ((hdecay x hx_cont hx_deriv hx0).1 t ht).1⟩

/-- Global asymptotic stability of `diseaseFreeEquilibrium subthresholdDFEParams` across all six
compartments on `feasibleRegion subthresholdDFEParams`. -/
theorem subthresholdDFEParams_globalAsymptoticStability :
    (∀ x : ℝ → EuclideanSpace ℝ (Fin 6), ContinuousOn x (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (controlledField subthresholdDFEParams (x t)) (Set.Ici 0) t) →
      (∀ t ≥ (0 : ℝ), x t ∈ feasibleRegion subthresholdDFEParams) →
      Filter.Tendsto x Filter.atTop (𝓝 (diseaseFreeEquilibrium subthresholdDFEParams))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 6),
      ContinuousOn x (Set.Ici 0) →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (controlledField subthresholdDFEParams (x t)) (Set.Ici 0) t) →
      (∀ t ≥ (0 : ℝ), x t ∈ feasibleRegion subthresholdDFEParams) →
      ‖x 0 - diseaseFreeEquilibrium subthresholdDFEParams‖ < δ →
      ∀ t ≥ (0 : ℝ), ‖x t - diseaseFreeEquilibrium subthresholdDFEParams‖ < ε) :=
  globalAsymptoticStability_dfe_on_feasibleRegion
    subthresholdDFEParams_isBiological rfl subthresholdDFEParams_re_lt_one

end GlobalStability

end Papers.arxiv_2209_15419
end
