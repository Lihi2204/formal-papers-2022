module

/- Source paper attribution (adapted work):
   Adapted from: Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   "A Bayesian Approach to CT Reconstruction with Uncertain Geometry",
   arXiv:2203.01045 (v1), https://arxiv.org/abs/2203.01045.
   Copyright (c) 2022 Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2203_01045.CorMetropolis
public import Papers.arxiv_2203_01045.MetropolisWithinGibbs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Fully Coupled Algorithm 2 Hierarchical Metropolis-within-Gibbs Markov Kernels

This module defines and verifies the fully coupled stochastic Markov kernels corresponding to
Algorithm 2 (`arXiv:2203.01045v1`, Section 4.2, lines 211–231), complementing the realized-sequence
definitions in `Papers.arxiv_2203_01045.MetropolisWithinGibbs`:

1. **Unconstrained Algorithm 2 kernel** (`xFistaGibbsKernel`, `alg2FistaKernel`): sequentially
   updates `λ`, `δ`, `c` (`k_Metro` MH steps), and `x` (`k_FISTA` warm-started FISTA steps driven
   by independent `(ξ_m, ξ_n) ~ N(0, I_m) ⊗ N(0, I_n)`), proving `IsMarkovKernel` for all sweeps.
2. **Nonnegativity-constrained Algorithm 2 kernel** (`deltaNonnegGibbsKernel`,
   `xNonnegFistaGibbsKernel`, `alg2NonnegFistaKernel`): wires the repaired nonnegative-prior
   conditional `deltaNonnegCondMeasure` (Eq. (10), `BayesianModel.lean`) and projected FISTA block
   kernel (`main.tex` line 231), proving agreement with `deltaGibbsKernel` on full-support states
   and probability-`1` invariance on `ctNonnegOrthant n` for `1 ≤ k_FISTA` and `0 < τ`.
3. **Kernel-level non-stationarity** (`not_invariant_xFistaGibbsKernel_one_one`): proves that for
   every interior step size `0 < τ < 1 / 2` on the 1D unit model, `xFistaGibbsKernel` does not
   leave the conditional stationary state invariant.

## Main declarations

- `Papers.arxiv_2203_01045.xFistaGibbsKernel`,
  `Papers.arxiv_2203_01045.alg2FistaKernel`,
  `Papers.arxiv_2203_01045.isMarkovKernel_alg2FistaKernel`,
  `Papers.arxiv_2203_01045.isMarkovKernel_pow_alg2FistaKernel`.
- `Papers.arxiv_2203_01045.deltaNonnegGibbsKernel`,
  `Papers.arxiv_2203_01045.deltaNonnegGibbsKernel_eq_deltaGibbsKernel`,
  `Papers.arxiv_2203_01045.xNonnegFistaGibbsKernel`,
  `Papers.arxiv_2203_01045.xNonnegFistaGibbsKernel_nonnegOrthant`,
  `Papers.arxiv_2203_01045.alg2NonnegFistaKernel`,
  `Papers.arxiv_2203_01045.alg2NonnegFistaKernel_nonnegOrthant`,
  `Papers.arxiv_2203_01045.pow_alg2NonnegFistaKernel_nonnegOrthant`.
- `Papers.arxiv_2203_01045.not_invariant_xFistaGibbsKernel_one_one`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal

namespace Papers.arxiv_2203_01045

section Alg2Kernels

variable {m n : ℕ}

private lemma isProbabilityMeasure_map_of_measurable' {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma map_id_prod_apply' {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) [IsSFiniteKernel κ] {u : α × β → γ}
    (hu : Measurable u) (a : α) :
    Kernel.map (Kernel.id ×ₖ κ) u a = (κ a).map (fun b ↦ u (a, b)) := by
  rw [Kernel.map_apply _ hu a, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hu measurable_prodMk_left]; rfl

private lemma measurable_supportCard {k : ℕ} :
    Measurable (supportCard : EuclideanSpace ℝ (Fin k) → ℕ) := by
  have heq : (supportCard : EuclideanSpace ℝ (Fin k) → ℕ) =
      fun x ↦ ∑ i : Fin k, if x i = 0 then 0 else 1 := by
    ext x; rw [supportCard_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : x i = 0 <;> simp [h]
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).measurable (measurableSet_singleton 0)

private lemma measurable_ctOrthantProj {k : ℕ} :
    Measurable (ctOrthantProj : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) := by
  have heq : (ctOrthantProj : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) =
      fun x ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm (fun i ↦ max (x i) 0) := by
    ext x i; simp [ctOrthantProj_apply]
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).max continuous_const)).measurable

private lemma measurable_rtoGrad_state {W : Type*} [MeasurableSpace W]
    {M : W → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {lam δ : W → ℝ} (hlam : Measurable lam) (hδ : Measurable δ)
    {ξm : W → EuclideanSpace ℝ (Fin m)} (hξm : Measurable ξm)
    {ξn y : W → EuclideanSpace ℝ (Fin n)} (hξn : Measurable ξn) (hy : Measurable y) :
    Measurable (fun w ↦ rtoGrad (M w) S_x b (lam w) (δ w) (ξm w) (ξn w) (y w)) := by
  have hMt : Measurable (fun w ↦ (M w)ᵀ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ hM.eval_matrix
  have hres₁ : Measurable (fun w ↦
      (M w).toEuclideanLin (y w) - b - (Real.sqrt (lam w))⁻¹ • ξm w) :=
    ((measurable_toEuclideanLin_apply hM hy).sub measurable_const).sub
      (((Real.continuous_sqrt.measurable.comp hlam).inv).smul hξm)
  have hS := (CFC.sqrt S_x⁻¹).toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hSt := (CFC.sqrt S_x⁻¹)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hres₂ : Measurable (fun w ↦
      (CFC.sqrt S_x⁻¹).toEuclideanLin (y w) - (Real.sqrt (δ w))⁻¹ • ξn w) :=
    (hS.comp hy).sub (((Real.continuous_sqrt.measurable.comp hδ).inv).smul hξn)
  simp_rw [rtoGrad_def]
  exact (hlam.smul (measurable_toEuclideanLin_apply hMt hres₁)).add (hδ.smul (hSt.comp hres₂))

private lemma measurable_fistaX_rtoGrad {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (k_FISTA : ℕ) (τ : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → EReal}
    {prox : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hprox_m : Measurable prox)
    (hprox : ∀ (M : Matrix (Fin m) (Fin n) ℝ) (lam δ : ℝ) (ξm : EuclideanSpace ℝ (Fin m))
        (ξn y : EuclideanSpace ℝ (Fin n)),
      TauCeti.proxGradStep (rtoGrad M S_x b lam δ ξm ξn) ψ τ.toNNReal y =
        prox (y - (τ.toNNReal : ℝ) • rtoGrad M S_x b lam δ ξm ξn y)) :
    Measurable (fun p : (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) ×
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦
      TauCeti.fistaX (rtoGrad (A p.1.2.1) S_x b p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
        ψ τ.toNNReal TauCeti.nesterovWeight p.1.1 k_FISTA) := by
  let W := (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) ×
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
  let gFun : W → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun p ↦
    rtoGrad (A p.1.2.1) S_x b p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2
  have hM : Measurable (fun p : W ↦ A p.1.2.1) :=
    hA.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hlam : Measurable (fun p : W ↦ p.1.2.2.1) := by fun_prop
  have hδ : Measurable (fun p : W ↦ p.1.2.2.2) := by fun_prop
  have hstate : ∀ k : ℕ, Measurable (fun p : W ↦
      TauCeti.fistaState (gFun p) ψ τ.toNNReal TauCeti.nesterovWeight p.1.1 k) := by
    intro k
    induction k with
    | zero =>
      simp only [TauCeti.fistaState_zero]
      exact (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)
    | succ k ih =>
      have hx_k := measurable_fst.comp ih
      have hy_k := measurable_snd.comp ih
      have hg := measurable_rtoGrad_state hM S_x b hlam hδ (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd) hy_k
      have hx_next : Measurable (fun p : W ↦ TauCeti.proxGradStep (gFun p) ψ τ.toNNReal
          (TauCeti.fistaState (gFun p) ψ τ.toNNReal TauCeti.nesterovWeight p.1.1 k).2) := by
        have heq : (fun p : W ↦ TauCeti.proxGradStep (gFun p) ψ τ.toNNReal
            (TauCeti.fistaState (gFun p) ψ τ.toNNReal TauCeti.nesterovWeight p.1.1 k).2) =
            fun p ↦ prox ((TauCeti.fistaState (gFun p) ψ τ.toNNReal
              TauCeti.nesterovWeight p.1.1 k).2 - (τ.toNNReal : ℝ) •
              gFun p (TauCeti.fistaState (gFun p) ψ τ.toNNReal
                TauCeti.nesterovWeight p.1.1 k).2) := funext fun p ↦ hprox _ _ _ _ _ _
        rw [heq]; exact hprox_m.comp (hy_k.sub (hg.const_smul (τ.toNNReal : ℝ)))
      have hy_next : Measurable (fun p : W ↦ TauCeti.proxGradStep (gFun p) ψ τ.toNNReal
            (TauCeti.fistaState (gFun p) ψ τ.toNNReal TauCeti.nesterovWeight p.1.1 k).2 +
          ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) •
            (TauCeti.proxGradStep (gFun p) ψ τ.toNNReal
              (TauCeti.fistaState (gFun p) ψ τ.toNNReal TauCeti.nesterovWeight p.1.1 k).2 -
            (TauCeti.fistaState (gFun p) ψ τ.toNNReal TauCeti.nesterovWeight p.1.1 k).1)) :=
        hx_next.add ((hx_next.sub hx_k).const_smul
          ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)))
      simpa only [TauCeti.fistaState_succ] using hx_next.prodMk hy_next
  exact measurable_fst.comp (hstate k_FISTA)

private lemma measurable_rtoFistaIter_state {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (k_FISTA : ℕ) (τ : ℝ) :
    Measurable (fun p : (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) ×
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦
      rtoFistaIter (A p.1.2.1) S_x b p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2 τ p.1.1 k_FISTA) := by
  simpa only [rtoFistaIter_def] using
    measurable_fistaX_rtoGrad hA S_x b k_FISTA τ measurable_id fun M lam δ ξm ξn y ↦
      TauCeti.proxGradStep_zero_regularizer (rtoGrad M S_x b lam δ ξm ξn) τ.toNNReal y

private lemma measurable_nonnegRtoFistaIter_state {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (k_FISTA : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Measurable (fun p : (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) ×
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦
      nonnegRtoFistaIter (A p.1.2.1) S_x b p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2 τ p.1.1 k_FISTA) := by
  simpa only [nonnegRtoFistaIter_def] using
    measurable_fistaX_rtoGrad hA S_x b k_FISTA τ measurable_ctOrthantProj fun M lam δ ξm ξn y ↦ by
      rw [TauCeti.proxGradStep_def, proximalMap_nonnegOrthantIndicator (Real.toNNReal_pos.mpr hτ),
        ctOrthantProj_def]

/-- Fourth Gibbs block Markov kernel for Algorithm 2 (unconstrained): draws Gaussian perturbations
`(ξ_m, ξ_n) ~ N(0, I_m) ⊗ N(0, I_n)` and updates `x` via `k_FISTA` FISTA iterations warm-started
at `z.1`, keeping `(c, λ, δ)` fixed. -/
def xFistaGibbsKernel (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k_FISTA : ℕ) (τ : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
      (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :=
  Kernel.map
    (Kernel.id ×ₖ Kernel.const _ ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n)))))
    (fun p ↦ alg2FistaStep A S_x b k_FISTA τ p.1 p.1.2.2.1 p.1.2.2.2 p.1.2.1 p.2.1 p.2.2)

theorem xFistaGibbsKernel_def (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k_FISTA : ℕ) (τ : ℝ) :
    xFistaGibbsKernel A S_x b k_FISTA τ = Kernel.map
      (Kernel.id ×ₖ Kernel.const _ ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))))
      (fun p ↦ alg2FistaStep A S_x b k_FISTA τ p.1 p.1.2.2.1 p.1.2.2.2 p.1.2.1 p.2.1 p.2.2) := by
  rfl

/-- Pointwise evaluation of `xFistaGibbsKernel` at state `z = (x, c, λ, δ)` for measurable `A`. -/
@[simp, grind =]
theorem xFistaGibbsKernel_apply {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (k_FISTA : ℕ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    xFistaGibbsKernel A S_x b k_FISTA τ z =
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
        (fun ξ ↦ alg2FistaStep A S_x b k_FISTA τ z z.2.2.1 z.2.2.2 z.2.1 ξ.1 ξ.2) := by
  have hu : Measurable (fun p : (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) ×
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦
      alg2FistaStep A S_x b k_FISTA τ p.1 p.1.2.2.1 p.1.2.2.2 p.1.2.1 p.2.1 p.2.2) := by
    simp only [alg2FistaStep_apply]
    exact (measurable_rtoFistaIter_state hA S_x b k_FISTA τ).prodMk
      (measurable_snd.comp measurable_fst)
  rw [xFistaGibbsKernel_def, map_id_prod_apply' _ hu z, Kernel.const_apply]

/-- `xFistaGibbsKernel` is a Markov kernel whenever `A` is measurable. -/
theorem isMarkovKernel_xFistaGibbsKernel {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (k_FISTA : ℕ) (τ : ℝ) :
    IsMarkovKernel (xFistaGibbsKernel A S_x b k_FISTA τ) := by
  refine ⟨fun z ↦ ?_⟩; rw [xFistaGibbsKernel_apply hA S_x b k_FISTA τ z]
  have hu : Measurable (fun ξ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      alg2FistaStep A S_x b k_FISTA τ z z.2.2.1 z.2.2.2 z.2.1 ξ.1 ξ.2) := by
    simp only [alg2FistaStep_apply]
    exact ((measurable_rtoFistaIter_state hA S_x b k_FISTA τ).comp
      (measurable_const.prodMk measurable_id)).prodMk measurable_const
  exact isProbabilityMeasure_map_of_measurable' hu

/-- Fully coupled unconstrained Algorithm 2 four-block hierarchical Metropolis-within-Gibbs
Markov kernel: sequentially samples `λ`, `δ`, `k_Metro` Metropolis–Hastings steps on `c`, and
`k_FISTA` warm-started FISTA steps on `x`. -/
def alg2FistaKernel (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c α_lam β_lam α_δ β_δ s : ℝ)
    (k_Metro k_FISTA : ℕ) (τ : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
      (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :=
  xFistaGibbsKernel A S_x b k_FISTA τ ∘ₖ corBlockMHKernel A b μ_c σ_c s k_Metro ∘ₖ
    deltaGibbsKernel S_x α_δ β_δ ∘ₖ lambdaGibbsKernel A b α_lam β_lam

theorem alg2FistaKernel_def (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c α_lam β_lam α_δ β_δ s : ℝ)
    (k_Metro k_FISTA : ℕ) (τ : ℝ) :
    alg2FistaKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro k_FISTA τ =
      xFistaGibbsKernel A S_x b k_FISTA τ ∘ₖ corBlockMHKernel A b μ_c σ_c s k_Metro ∘ₖ
        deltaGibbsKernel S_x α_δ β_δ ∘ₖ lambdaGibbsKernel A b α_lam β_lam := by rfl

/-- `alg2FistaKernel` is a Markov kernel for measurable `A`, positive-definite `S_x`, and positive
hyperprior/MH parameters. -/
theorem isMarkovKernel_alg2FistaKernel {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c : ℝ) {α_lam β_lam α_δ β_δ s : ℝ} (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) (hs : 0 < s) (k_Metro k_FISTA : ℕ) (τ : ℝ) :
    IsMarkovKernel (alg2FistaKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro k_FISTA τ) := by
  have := isMarkovKernel_lambdaGibbsKernel hA b hα_lam hβ_lam
  have := isMarkovKernel_deltaGibbsKernel hS hα_δ hβ_δ
  have := isMarkovKernel_corBlockMHKernel A b μ_c σ_c hs k_Metro
  have := isMarkovKernel_xFistaGibbsKernel hA S_x b k_FISTA τ
  rw [alg2FistaKernel_def]; infer_instance

/-- Every `k_Gibbs`-sweep iterate `(alg2FistaKernel ...)^k_Gibbs` is a Markov kernel. -/
theorem isMarkovKernel_pow_alg2FistaKernel {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c : ℝ) {α_lam β_lam α_δ β_δ s : ℝ} (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) (hs : 0 < s) (k_Metro k_FISTA k_Gibbs : ℕ) (τ : ℝ) :
    IsMarkovKernel
      ((alg2FistaKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro k_FISTA τ) ^ k_Gibbs) := by
  have := isMarkovKernel_alg2FistaKernel hA hS b μ_c σ_c hα_lam hβ_lam hα_δ hβ_δ hs
    k_Metro k_FISTA τ
  infer_instance

private lemma measurable_gammaPDF_deltaNonneg {k : ℕ} (S_x : Matrix (Fin k) (Fin k) ℝ)
    (α_δ β_δ : ℝ) :
    Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin k) × ℝ × ℝ × ℝ) (δ' : ℝ) ↦
      ProbabilityTheory.gammaPDF (deltaNonnegCondShape w.1 α_δ)
        (deltaCondRate S_x w.1 β_δ) δ') := by
  have hrate : Measurable (fun w : EuclideanSpace ℝ (Fin k) × ℝ × ℝ × ℝ ↦
      deltaCondRate S_x w.1 β_δ) := by
    simp_rw [deltaCondRate_apply]
    exact (((measurable_weightedNormSq S_x).comp measurable_fst).const_mul (1 / 2)).add
      measurable_const
  have hF : ∀ j : ℕ, Measurable (fun p : (EuclideanSpace ℝ (Fin k) × ℝ × ℝ × ℝ) × ℝ ↦
      ProbabilityTheory.gammaPDF ((j : ℝ) / 2 + α_δ) (deltaCondRate S_x p.1.1 β_δ) p.2) := by
    intro j
    have heq : (fun p : (EuclideanSpace ℝ (Fin k) × ℝ × ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal (if 0 ≤ p.2 then
          (deltaCondRate S_x p.1.1 β_δ) ^ ((j : ℝ) / 2 + α_δ) /
            Real.Gamma ((j : ℝ) / 2 + α_δ) * p.2 ^ (((j : ℝ) / 2 + α_δ) - 1) *
            Real.exp (-(deltaCondRate S_x p.1.1 β_δ * p.2)) else 0)) =
        fun p ↦ ProbabilityTheory.gammaPDF ((j : ℝ) / 2 + α_δ)
          (deltaCondRate S_x p.1.1 β_δ) p.2 := by
      ext ⟨w, t⟩; exact (gammaPDF_eq _ _ _).symm
    rw [← heq]
    refine ENNReal.measurable_ofReal.comp (Measurable.ite
      (measurableSet_le measurable_const measurable_snd) ?_ measurable_const)
    exact ((((hrate.comp measurable_fst).pow_const _).div_const _).mul
      (measurable_snd.pow_const _)).mul
      (Real.measurable_exp.comp (((hrate.comp measurable_fst).mul measurable_snd).neg))
  have hcard : Measurable (fun p : (EuclideanSpace ℝ (Fin k) × ℝ × ℝ × ℝ) × ℝ ↦
      supportCard p.1.1) :=
    measurable_supportCard.comp (measurable_fst.comp measurable_fst)
  intro s hs
  have hpre : (Function.uncurry fun (w : EuclideanSpace ℝ (Fin k) × ℝ × ℝ × ℝ) (δ' : ℝ) ↦
      ProbabilityTheory.gammaPDF (deltaNonnegCondShape w.1 α_δ)
        (deltaCondRate S_x w.1 β_δ) δ') ⁻¹' s =
      ⋃ j : ℕ, {p | supportCard p.1.1 = j} ∩
        {p | ProbabilityTheory.gammaPDF ((j : ℝ) / 2 + α_δ)
          (deltaCondRate S_x p.1.1 β_δ) p.2 ∈ s} := by
    ext ⟨w, δ'⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Function.uncurry, deltaNonnegCondShape_apply]
    exact ⟨fun h ↦ ⟨supportCard w.1, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun j ↦
    (hcard (measurableSet_singleton j)).inter (hF j hs)

/-- Nonnegative-prior `δ` Gibbs block Markov kernel (`main.tex` Section 4.2, line 231 & repaired
Eq. (10)): updates `δ` from `deltaNonnegCondMeasure S_x z.1 α_δ β_δ` while holding `(x, c, λ)`
fixed. -/
def deltaNonnegGibbsKernel {k : ℕ} (S_x : Matrix (Fin k) (Fin k) ℝ) (α_δ β_δ : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin k) × ℝ × ℝ × ℝ)
      (EuclideanSpace ℝ (Fin k) × ℝ × ℝ × ℝ) :=
  Kernel.map (Kernel.id ×ₖ Kernel.withDensity (Kernel.const _ volume)
    (fun z δ' ↦ ProbabilityTheory.gammaPDF (deltaNonnegCondShape z.1 α_δ)
      (deltaCondRate S_x z.1 β_δ) δ'))
    (fun p ↦ (p.1.1, p.1.2.1, p.1.2.2.1, p.2))

theorem deltaNonnegGibbsKernel_def {k : ℕ} (S_x : Matrix (Fin k) (Fin k) ℝ) (α_δ β_δ : ℝ) :
    deltaNonnegGibbsKernel S_x α_δ β_δ =
      Kernel.map (Kernel.id ×ₖ Kernel.withDensity (Kernel.const _ volume)
        (fun z δ' ↦ ProbabilityTheory.gammaPDF (deltaNonnegCondShape z.1 α_δ)
          (deltaCondRate S_x z.1 β_δ) δ'))
        (fun p ↦ (p.1.1, p.1.2.1, p.1.2.2.1, p.2)) := by rfl

/-- Pointwise evaluation of `deltaNonnegGibbsKernel` at state `z = (x, c, λ, δ)`. -/
@[simp, grind =]
theorem deltaNonnegGibbsKernel_apply {k : ℕ} (S_x : Matrix (Fin k) (Fin k) ℝ) (α_δ β_δ : ℝ)
    (z : EuclideanSpace ℝ (Fin k) × ℝ × ℝ × ℝ) :
    deltaNonnegGibbsKernel S_x α_δ β_δ z =
      (deltaNonnegCondMeasure S_x z.1 α_δ β_δ).map (fun δ' ↦ (z.1, z.2.1, z.2.2.1, δ')) := by
  let Z := EuclideanSpace ℝ (Fin k) × ℝ × ℝ × ℝ
  have hg := measurable_gammaPDF_deltaNonneg S_x α_δ β_δ
  have : IsSFiniteKernel (Kernel.withDensity (Kernel.const Z volume)
      (fun w δ' ↦ ProbabilityTheory.gammaPDF (deltaNonnegCondShape w.1 α_δ)
        (deltaCondRate S_x w.1 β_δ) δ')) :=
    Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ ENNReal.ofReal_ne_top)
  rw [deltaNonnegGibbsKernel_def, map_id_prod_apply' _ (by fun_prop) z,
    Kernel.withDensity_apply _ hg z, Kernel.const_apply, deltaNonnegCondMeasure_def, gammaMeasure]

/-- `deltaNonnegGibbsKernel` is a Markov kernel for `S_x.PosDef`, `0 < α_δ`, `0 < β_δ`. -/
theorem isMarkovKernel_deltaNonnegGibbsKernel {k : ℕ} {S_x : Matrix (Fin k) (Fin k) ℝ}
    (hS : S_x.PosDef) {α_δ β_δ : ℝ} (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) :
    IsMarkovKernel (deltaNonnegGibbsKernel S_x α_δ β_δ) := by
  refine ⟨fun z ↦ ?_⟩; rw [deltaNonnegGibbsKernel_apply S_x α_δ β_δ z]
  have := isProbabilityMeasure_deltaNonnegCondMeasure hS z.1 hα_δ hβ_δ
  exact isProbabilityMeasure_map_of_measurable' (by fun_prop)

/-- On full-support states (`∀ i, z.1 i ≠ 0`), `deltaNonnegGibbsKernel` coincides with
`deltaGibbsKernel`. -/
theorem deltaNonnegGibbsKernel_eq_deltaGibbsKernel {k : ℕ} (S_x : Matrix (Fin k) (Fin k) ℝ)
    (α_δ β_δ : ℝ) {z : EuclideanSpace ℝ (Fin k) × ℝ × ℝ × ℝ} (hx : ∀ i, z.1 i ≠ 0) :
    deltaNonnegGibbsKernel S_x α_δ β_δ z = deltaGibbsKernel S_x α_δ β_δ z := by
  rw [deltaNonnegGibbsKernel_apply, deltaGibbsKernel_apply,
    deltaNonnegCondMeasure_eq_deltaCondMeasure S_x hx]

/-- Fourth Gibbs block Markov kernel for nonnegativity-constrained Algorithm 2: draws
`(ξ_m, ξ_n) ~ N(0, I_m) ⊗ N(0, I_n)` and updates `x` via `k_FISTA` projected FISTA iterations
warm-started at `z.1`, keeping `(c, λ, δ)` fixed. -/
def xNonnegFistaGibbsKernel (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k_FISTA : ℕ) (τ : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
      (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :=
  Kernel.map
    (Kernel.id ×ₖ Kernel.const _ ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n)))))
    (fun p ↦ alg2NonnegFistaStep A S_x b k_FISTA τ p.1 p.1.2.2.1 p.1.2.2.2 p.1.2.1 p.2.1 p.2.2)

theorem xNonnegFistaGibbsKernel_def (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (k_FISTA : ℕ) (τ : ℝ) :
    xNonnegFistaGibbsKernel A S_x b k_FISTA τ = Kernel.map
      (Kernel.id ×ₖ Kernel.const _ ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))))
      (fun p ↦ alg2NonnegFistaStep A S_x b k_FISTA τ
        p.1 p.1.2.2.1 p.1.2.2.2 p.1.2.1 p.2.1 p.2.2) := by rfl

/-- Pointwise evaluation of `xNonnegFistaGibbsKernel` at state `z = (x, c, λ, δ)` for measurable
`A` and `0 < τ`. -/
@[simp, grind =]
theorem xNonnegFistaGibbsKernel_apply {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (k_FISTA : ℕ)
    {τ : ℝ} (hτ : 0 < τ) (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    xNonnegFistaGibbsKernel A S_x b k_FISTA τ z =
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
        (fun ξ ↦ alg2NonnegFistaStep A S_x b k_FISTA τ z z.2.2.1 z.2.2.2 z.2.1 ξ.1 ξ.2) := by
  have hu : Measurable (fun p : (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) ×
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦
      alg2NonnegFistaStep A S_x b k_FISTA τ p.1 p.1.2.2.1 p.1.2.2.2 p.1.2.1 p.2.1 p.2.2) := by
    simp only [alg2NonnegFistaStep_apply]
    exact (measurable_nonnegRtoFistaIter_state hA S_x b k_FISTA hτ).prodMk
      (measurable_snd.comp measurable_fst)
  rw [xNonnegFistaGibbsKernel_def, map_id_prod_apply' _ hu z, Kernel.const_apply]

/-- `xNonnegFistaGibbsKernel` is a Markov kernel whenever `A` is measurable and `0 < τ`. -/
theorem isMarkovKernel_xNonnegFistaGibbsKernel {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (k_FISTA : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    IsMarkovKernel (xNonnegFistaGibbsKernel A S_x b k_FISTA τ) := by
  refine ⟨fun z ↦ ?_⟩; rw [xNonnegFistaGibbsKernel_apply hA S_x b k_FISTA hτ z]
  have hu : Measurable (fun ξ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      alg2NonnegFistaStep A S_x b k_FISTA τ z z.2.2.1 z.2.2.2 z.2.1 ξ.1 ξ.2) := by
    simp only [alg2NonnegFistaStep_apply]
    exact ((measurable_nonnegRtoFistaIter_state hA S_x b k_FISTA hτ).comp
      (measurable_const.prodMk measurable_id)).prodMk measurable_const
  exact isProbabilityMeasure_map_of_measurable' hu

/-- Whenever `1 ≤ k_FISTA` and `0 < τ`, `xNonnegFistaGibbsKernel` places full probability mass `1`
on `{w | w.1 ∈ ctNonnegOrthant n}` from every state `z`. -/
theorem xNonnegFistaGibbsKernel_nonnegOrthant {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {k_FISTA : ℕ} (hk : 1 ≤ k_FISTA) {τ : ℝ} (hτ : 0 < τ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    xNonnegFistaGibbsKernel A S_x b k_FISTA τ z
      {w : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | w.1 ∈ ctNonnegOrthant n} = 1 := by
  have hS_meas : MeasurableSet
      {w : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | w.1 ∈ ctNonnegOrthant n} :=
    (isClosed_ctNonnegOrthant n).measurableSet.preimage measurable_fst
  have hu : Measurable (fun ξ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      alg2NonnegFistaStep A S_x b k_FISTA τ z z.2.2.1 z.2.2.2 z.2.1 ξ.1 ξ.2) := by
    simp only [alg2NonnegFistaStep_apply]
    exact ((measurable_nonnegRtoFistaIter_state hA S_x b k_FISTA hτ).comp
      (measurable_const.prodMk measurable_id)).prodMk measurable_const
  rw [xNonnegFistaGibbsKernel_apply hA S_x b k_FISTA hτ z, Measure.map_apply hu hS_meas]
  have hpre : (fun ξ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      alg2NonnegFistaStep A S_x b k_FISTA τ z z.2.2.1 z.2.2.2 z.2.1 ξ.1 ξ.2) ⁻¹'
      {w | w.1 ∈ ctNonnegOrthant n} = Set.univ := by
    ext ξ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact alg2NonnegFistaStep_fst_mem_ctNonnegOrthant A S_x b hk hτ z _ _ _ ξ.1 ξ.2
  rw [hpre, measure_univ]

/-- Fully coupled nonnegativity-constrained Algorithm 2 four-block hierarchical
Metropolis-within-Gibbs Markov kernel (`main.tex` Section 4.2, line 231): updates `λ` via
`lambdaGibbsKernel`, `δ` via `deltaNonnegGibbsKernel` (repaired Eq. (10)), `c` via
`corBlockMHKernel`, and `x` via `xNonnegFistaGibbsKernel` (`k_FISTA` projected FISTA steps). -/
def alg2NonnegFistaKernel (A : ℝ → Matrix (Fin m) (Fin n) ℝ) (S_x : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c α_lam β_lam α_δ β_δ s : ℝ)
    (k_Metro k_FISTA : ℕ) (τ : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ)
      (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :=
  xNonnegFistaGibbsKernel A S_x b k_FISTA τ ∘ₖ corBlockMHKernel A b μ_c σ_c s k_Metro ∘ₖ
    deltaNonnegGibbsKernel S_x α_δ β_δ ∘ₖ lambdaGibbsKernel A b α_lam β_lam

theorem alg2NonnegFistaKernel_def (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (S_x : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c α_lam β_lam α_δ β_δ s : ℝ) (k_Metro k_FISTA : ℕ) (τ : ℝ) :
    alg2NonnegFistaKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro k_FISTA τ =
      xNonnegFistaGibbsKernel A S_x b k_FISTA τ ∘ₖ corBlockMHKernel A b μ_c σ_c s k_Metro ∘ₖ
        deltaNonnegGibbsKernel S_x α_δ β_δ ∘ₖ lambdaGibbsKernel A b α_lam β_lam := by rfl

/-- `alg2NonnegFistaKernel` is a Markov kernel for measurable `A`, positive-definite `S_x`,
positive hyperprior/MH parameters, and `0 < τ`. -/
theorem isMarkovKernel_alg2NonnegFistaKernel {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c : ℝ) {α_lam β_lam α_δ β_δ s : ℝ} (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) (hs : 0 < s) (k_Metro k_FISTA : ℕ)
    {τ : ℝ} (hτ : 0 < τ) :
    IsMarkovKernel
      (alg2NonnegFistaKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro k_FISTA τ) := by
  have := isMarkovKernel_lambdaGibbsKernel hA b hα_lam hβ_lam
  have := isMarkovKernel_deltaNonnegGibbsKernel hS hα_δ hβ_δ
  have := isMarkovKernel_corBlockMHKernel A b μ_c σ_c hs k_Metro
  have := isMarkovKernel_xNonnegFistaGibbsKernel hA S_x b k_FISTA hτ
  rw [alg2NonnegFistaKernel_def]; infer_instance

/-- Every `k_Gibbs`-sweep iterate `(alg2NonnegFistaKernel ...)^k_Gibbs` is a Markov kernel. -/
theorem isMarkovKernel_pow_alg2NonnegFistaKernel {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) {α_lam β_lam α_δ β_δ s : ℝ}
    (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam) (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ)
    (hs : 0 < s) (k_Metro k_FISTA k_Gibbs : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    IsMarkovKernel
      ((alg2NonnegFistaKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro k_FISTA τ) ^
        k_Gibbs) := by
  have := isMarkovKernel_alg2NonnegFistaKernel hA hS b μ_c σ_c hα_lam hβ_lam hα_δ hβ_δ hs
    k_Metro k_FISTA hτ
  infer_instance

/-- Single-sweep nonnegativity invariance of `alg2NonnegFistaKernel`: for `1 ≤ k_FISTA` and
`0 < τ`, one full sweep assigns probability `1` to `{w | w.1 ∈ ctNonnegOrthant n}`. -/
theorem alg2NonnegFistaKernel_nonnegOrthant {A : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A)
    {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef) (b : EuclideanSpace ℝ (Fin m))
    (μ_c σ_c : ℝ) {α_lam β_lam α_δ β_δ s : ℝ} (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam)
    (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ) (hs : 0 < s) (k_Metro : ℕ)
    {k_FISTA : ℕ} (hk : 1 ≤ k_FISTA) {τ : ℝ} (hτ : 0 < τ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    alg2NonnegFistaKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro k_FISTA τ z
      {w : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | w.1 ∈ ctNonnegOrthant n} = 1 := by
  have := isMarkovKernel_lambdaGibbsKernel hA b hα_lam hβ_lam
  have := isMarkovKernel_deltaNonnegGibbsKernel hS hα_δ hβ_δ
  have := isMarkovKernel_corBlockMHKernel A b μ_c σ_c hs k_Metro
  have := isMarkovKernel_xNonnegFistaGibbsKernel hA S_x b k_FISTA hτ
  have hS_meas : MeasurableSet
      {w : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | w.1 ∈ ctNonnegOrthant n} :=
    (isClosed_ctNonnegOrthant n).measurableSet.preimage measurable_fst
  let κ_pre := corBlockMHKernel A b μ_c σ_c s k_Metro ∘ₖ
    deltaNonnegGibbsKernel S_x α_δ β_δ ∘ₖ lambdaGibbsKernel A b α_lam β_lam
  have hmk : IsMarkovKernel κ_pre := by infer_instance
  have hcongr : (fun a ↦ xNonnegFistaGibbsKernel A S_x b k_FISTA τ a
      {w : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | w.1 ∈ ctNonnegOrthant n}) = fun _ ↦ 1 :=
    funext fun a ↦ xNonnegFistaGibbsKernel_nonnegOrthant hA S_x b hk hτ a
  rw [alg2NonnegFistaKernel_def, Kernel.comp_assoc, Kernel.comp_assoc,
    Kernel.comp_apply' _ _ _ hS_meas, hcongr, lintegral_const, measure_univ, mul_one]

/-- Multi-sweep nonnegativity invariance: for `1 ≤ k_FISTA`, `0 < τ`, and every `k_Gibbs : ℕ`,
`(alg2NonnegFistaKernel ...)^(k_Gibbs + 1)` assigns probability `1` to
`{w | w.1 ∈ ctNonnegOrthant n}`. -/
theorem pow_alg2NonnegFistaKernel_nonnegOrthant {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) {S_x : Matrix (Fin n) (Fin n) ℝ} (hS : S_x.PosDef)
    (b : EuclideanSpace ℝ (Fin m)) (μ_c σ_c : ℝ) {α_lam β_lam α_δ β_δ s : ℝ}
    (hα_lam : 0 < α_lam) (hβ_lam : 0 < β_lam) (hα_δ : 0 < α_δ) (hβ_δ : 0 < β_δ)
    (hs : 0 < s) (k_Metro : ℕ) {k_FISTA : ℕ} (hk : 1 ≤ k_FISTA) (k_Gibbs : ℕ)
    {τ : ℝ} (hτ : 0 < τ) (z : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ) :
    (alg2NonnegFistaKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s k_Metro k_FISTA τ ^
        (k_Gibbs + 1)) z
      {w : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | w.1 ∈ ctNonnegOrthant n} = 1 := by
  have hmk := isMarkovKernel_alg2NonnegFistaKernel hA hS b μ_c σ_c hα_lam hβ_lam hα_δ hβ_δ hs
    k_Metro k_FISTA hτ
  have hS_meas : MeasurableSet
      {w : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | w.1 ∈ ctNonnegOrthant n} :=
    (isClosed_ctNonnegOrthant n).measurableSet.preimage measurable_fst
  have hcongr : (fun a ↦ alg2NonnegFistaKernel A S_x b μ_c σ_c α_lam β_lam α_δ β_δ s
      k_Metro k_FISTA τ a {w : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × ℝ | w.1 ∈ ctNonnegOrthant n}) =
      fun _ ↦ 1 :=
    funext fun a ↦ alg2NonnegFistaKernel_nonnegOrthant hA hS b μ_c σ_c hα_lam hβ_lam
      hα_δ hβ_δ hs k_Metro hk hτ a
  rw [Nat.add_comm k_Gibbs 1, Kernel.pow_add _ 1 k_Gibbs, pow_one,
    Kernel.comp_apply' _ _ _ hS_meas, hcongr, lintegral_const, measure_univ, mul_one]

/-- Coupled-kernel form of truncated-FISTA non-stationarity: for every interior FISTA step size
`0 < τ < 1 / 2` on the 1D unit model, the fourth Gibbs block kernel `xFistaGibbsKernel` does not
leave the conditional stationary state `(xCondMeasure ...) × δ_{(0, 1, 1)}` invariant. -/
theorem not_invariant_xFistaGibbsKernel_one_one {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / 2) :
    ¬ ProbabilityTheory.Kernel.Invariant
      (xFistaGibbsKernel (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 1 τ)
      ((xCondMeasure (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 0 1 1).map
        (fun x ↦ (x, (0 : ℝ), (1 : ℝ), (1 : ℝ)))) := by
  let A₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let μx : Measure (EuclideanSpace ℝ (Fin 1)) := xCondMeasure A₁ 1 0 0 1 1
  let μξ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (stdGaussian (EuclideanSpace ℝ (Fin 1))).prod (stdGaussian (EuclideanSpace ℝ (Fin 1)))
  let mkState : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) × ℝ × ℝ × ℝ :=
    fun x ↦ (x, 0, 1, 1)
  have hA₁ : Measurable A₁ := measurable_const
  have hmk : Measurable mkState := by fun_prop
  intro hinv
  have hbind := hinv.def
  have hfst : ((μx.map mkState).bind (xFistaGibbsKernel A₁ 1 0 1 τ)).map Prod.fst =
      (μx.map mkState).map Prod.fst := congr_arg (Measure.map Prod.fst) hbind
  have hrhs : (μx.map mkState).map Prod.fst = μx := by
    rw [Measure.map_map measurable_fst hmk]; exact Measure.map_id
  let F : EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ rtoFistaIter 1 1 0 1 1 p.2.1 p.2.2 τ p.1 1
  have hF_meas : Measurable F := by
    rw [show F = fun p ↦ (1 - 2 * τ) • p.1 + τ • p.2.1 + τ • p.2.2 from
      funext fun p ↦ rtoFistaIter_one_one_step_one hτ_pos p.2.1 p.2.2 p.1]; fun_prop
  have hlhs : ((μx.map mkState).bind (xFistaGibbsKernel A₁ 1 0 1 τ)).map Prod.fst =
      (μx.prod μξ).map F := by
    ext E hE
    have hκ_meas := (xFistaGibbsKernel A₁ 1 0 1 τ).measurable.aemeasurable (μ := μx.map mkState)
    rw [Measure.map_apply measurable_fst hE,
      Measure.bind_apply (measurable_fst hE) hκ_meas,
      lintegral_map ((xFistaGibbsKernel A₁ 1 0 1 τ).measurable_coe (measurable_fst hE)) hmk,
      Measure.map_apply hF_meas hE, Measure.prod_apply (hF_meas hE)]
    refine lintegral_congr fun x₀ ↦ ?_
    rw [xFistaGibbsKernel_apply hA₁ 1 0 1 τ (mkState x₀)]
    have hstep_eq : (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        alg2FistaStep A₁ 1 0 1 τ (mkState x₀) 1 1 0 ξ.1 ξ.2) =
        fun ξ ↦ mkState (F (x₀, ξ)) := by
      funext ξ; simp only [alg2FistaStep_apply, F, A₁, mkState]
    have hstep_m : Measurable (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        alg2FistaStep A₁ 1 0 1 τ (mkState x₀) 1 1 0 ξ.1 ξ.2) := by
      rw [hstep_eq]; exact hmk.comp (hF_meas.comp (measurable_const.prodMk measurable_id))
    rw [Measure.map_apply hstep_m (measurable_fst hE), hstep_eq]; rfl
  rw [hlhs, hrhs] at hfst
  exact (map_rtoFistaIter_one_ne_xCondMeasure hτ_pos hτ_lt).2.2 hfst

end Alg2Kernels

end Papers.arxiv_2203_01045
