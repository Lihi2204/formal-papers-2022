module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.StepDecomposition

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Expected Stable Prediction Difference and Bias/Staleness Remainder Bounds (`AsyncDrop`)

This module formalizes in Lean with standard Lean axioms the exact NTK + bias + staleness
decomposition of $\mathbb{E}_{\mathbf{M}_t}[\mathbf{I}_{1,t}]$ from Appendix D.5 of
arXiv:2210.16105 (v1) and Euclidean norm bounds on the three remainder vectors
$\boldsymbol{\gamma}_{1,t}, \boldsymbol{\gamma}_{2,t}, \boldsymbol{\gamma}_{3,t}$.

## Main declarations

* `Papers.arxiv_2210_16105.unscaledFullGrad`: division-free helper for
  $\xi^{-1} \nabla_{\mathbf{w}_r} \mathcal{L}(\mathbf{W})$ valid at $\xi = 0$.
* `Papers.arxiv_2210_16105.gamma1`, `Papers.arxiv_2210_16105.gamma2`,
  `Papers.arxiv_2210_16105.gamma3`: surrogate bias drift, delayed gradient staleness, and
  delayed surrogate bias staleness remainder vectors.
* `Papers.arxiv_2210_16105.integral_stepI1_eq`: exact identity
  $\mathbb{E}_{\mathbf{M}_t}[\mathbf{I}_{1,t}] = \xi \theta \eta (\mathbf{H}(\mathbf{W}_t) -
  \mathbf{H}(\mathbf{W}_t)^\perp)(\mathbf{u}_t - \mathbf{y}) + \boldsymbol{\gamma}_{1,t} +
  \boldsymbol{\gamma}_{2,t} + \boldsymbol{\gamma}_{3,t}$.
* `Papers.arxiv_2210_16105.norm_gamma1_le`, `Papers.arxiv_2210_16105.norm_gamma2_le`,
  `Papers.arxiv_2210_16105.norm_gamma3_le`: Euclidean norm bounds on $\boldsymbol{\gamma}_{1,t},
  \boldsymbol{\gamma}_{2,t}, \boldsymbol{\gamma}_{3,t}$.

## Source correspondence

* Appendix D.5 (`AsyncDrop.tex`, lines 1362–1435): decomposition of
  $\mathbb{E}_{\mathbf{M}_t}[\mathbf{I}_{1,t}]$ and norm estimates on
  $\boldsymbol{\gamma}_{1,t}, \boldsymbol{\gamma}_{2,t}, \boldsymbol{\gamma}_{3,t}$.

## Formalization Notes

* Appendix D.5 (`AsyncDrop.tex`, line 1387): omits the leading $\xi$ factor on
  $(\mathbf{H}(t) - \mathbf{H}(t)^\perp)(\mathbf{u}_t - \mathbf{y})$.
* Appendix D.5 (`AsyncDrop.tex`, lines 1395, 1414, 1433): coordinatewise $m$ powers and missing
  $\|\mathbf{u}_{\mathrm{curr}} - \mathbf{y}\|_2$ / $\sqrt{n}$ scaling in the heuristic
  displays are replaced by exact Frobenius and flip-set bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-- Unscaled full-network gradient helper $\xi^{-1} \nabla_{\mathbf{w}_r} \mathcal{L}(\mathbf{W}) =
\sum_{i=1}^n \sum_{j=1}^p a_{r j} (u^{(i)} - y_i) \mathbb{I}\{\hat{\mathbf{x}}_i^{(j)};
\mathbf{w}_r\} \hat{\mathbf{x}}_i^{(j)}$, defined division-free for all $\xi \in [0, 1]$. -/
def unscaledFullGrad {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin n, ∑ j : Fin p,
    (a r j * (predVec ξ a X W i - y i) * actInd (X i j) (W r)) • X i j

theorem unscaledFullGrad_def {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    unscaledFullGrad ξ a X y W r =
      ∑ i : Fin n, ∑ j : Fin p,
        (a r j * (predVec ξ a X W i - y i) * actInd (X i j) (W r)) • X i j := rfl

/-- Surrogate bias drift vector $\boldsymbol{\gamma}_{1,t} \in \mathbb{R}^n$ (`AsyncDrop.tex` line
1388). -/
def gamma1 {n m p d : ℕ} (ξ : ℝ) (S : ℕ) (η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ W_curr : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun i : Fin n ↦ ξ * (1 - ξ) * activeProb ξ S * η *
    ∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
      a r j * ⟪X i j, epsVec a X W_curr r⟫ * actInd (X i j) (W_curr r)

@[simp] theorem gamma1_apply {n m p d : ℕ} (ξ : ℝ) (S : ℕ) (η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ W_curr : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    gamma1 ξ S η a X R W₀ W_curr i =
      ξ * (1 - ξ) * activeProb ξ S * η *
        ∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
          a r j * ⟪X i j, epsVec a X W_curr r⟫ * actInd (X i j) (W_curr r) := rfl

/-- Delayed gradient staleness vector $\boldsymbol{\gamma}_{2,t} \in \mathbb{R}^n$ (`AsyncDrop.tex`
line 1389). -/
def gamma2 {n m p d : ℕ} (ξ : ℝ) (S : ℕ) (η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun i : Fin n ↦ ξ * activeProb ξ S * η *
    ∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
      a r j * ⟪X i j, unscaledFullGrad ξ a X y W_del r - unscaledFullGrad ξ a X y W_curr r⟫ *
        actInd (X i j) (W_curr r)

@[simp] theorem gamma2_apply {n m p d : ℕ} (ξ : ℝ) (S : ℕ) (η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    gamma2 ξ S η a X y R W₀ W_curr W_del i =
      ξ * activeProb ξ S * η *
        ∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
          a r j * ⟪X i j, unscaledFullGrad ξ a X y W_del r - unscaledFullGrad ξ a X y W_curr r⟫ *
            actInd (X i j) (W_curr r) := rfl

/-- Delayed surrogate bias staleness vector $\boldsymbol{\gamma}_{3,t} \in \mathbb{R}^n$
(`AsyncDrop.tex` line 1390). -/
def gamma3 {n m p d : ℕ} (ξ : ℝ) (S : ℕ) (η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun i : Fin n ↦ ξ * (1 - ξ) * activeProb ξ S * η *
    ∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
      a r j * ⟪X i j, epsVec a X W_del r - epsVec a X W_curr r⟫ * actInd (X i j) (W_curr r)

@[simp] theorem gamma3_apply {n m p d : ℕ} (ξ : ℝ) (S : ℕ) (η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    gamma3 ξ S η a X R W₀ W_curr W_del i =
      ξ * (1 - ξ) * activeProb ξ S * η *
        ∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
          a r j * ⟪X i j, epsVec a X W_del r - epsVec a X W_curr r⟫ *
            actInd (X i j) (W_curr r) := rfl

/-- Exact decomposition of $\mathbb{E}_{\mathbf{M}_t}[\mathbf{I}_{1,t}] =
\xi \theta \eta (\mathbf{H}(\mathbf{W}_t) - \mathbf{H}(\mathbf{W}_t)^\perp)(\mathbf{u}_t -
\mathbf{y}) + \boldsymbol{\gamma}_{1,t} + \boldsymbol{\gamma}_{2,t} + \boldsymbol{\gamma}_{3,t}$,
preserving the missing $\xi$ factor of `AsyncDrop.tex` line 1387. -/
theorem integral_stepI1_eq {n S m p d : ℕ} (ξ : I) (η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hW_curr : ∀ r : Fin m, ‖W_curr r - W₀ r‖ ≤ R)
    (hW_next : ∀ M : Fin S → Fin m → ℝ, IsBinaryMask M →
      ∀ r : Fin m, ‖asyncDropStep η M a X y W_curr W_del r - W₀ r‖ ≤ R) :
    ∫ M, stepI1 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)
        ∂(stepMaskMeasure S m ξ) =
      ((ξ : ℝ) * activeProb (ξ : ℝ) S * η) •
        ((ntkMatrix a X W_curr - ntkFlipMatrix a X W₀ W_curr R).toEuclideanLin
          (predVec (ξ : ℝ) a X W_curr - y)) +
      gamma1 (ξ : ℝ) S η a X R W₀ W_curr +
      gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del +
      gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del := by
  set μ := stepMaskMeasure S m ξ
  have hint_g : ∀ r : Fin m, Integrable (fun M : Fin S → Fin m → ℝ ↦
      aggSurrogateGrad M a X y W_del r) μ := fun r ↦ integrable_aggSurrogateGrad ξ a X y W_del r
  have hae_coord : ∀ i : Fin n, (fun M : Fin S → Fin m → ℝ ↦
      stepI1 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) i) =ᵐ[μ]
      fun M ↦ (ξ : ℝ) * η * ∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
        a r j * ⟪X i j, aggSurrogateGrad M a X y W_del r⟫ * actInd (X i j) (W_curr r) := by
    intro i
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    simp only [stepI1_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    have hnot : ¬ actChangeEvent (X i j) R (W₀ r) := mem_actStableSet.mp hr
    have hact_eq : actInd (X i j) (asyncDropStep η M a X y W_curr W_del r) =
        actInd (X i j) (W_curr r) := by
      rw [actInd_eq_of_not_actChangeEvent hnot (hW_next M hM r),
        actInd_eq_of_not_actChangeEvent hnot (hW_curr r)]
    have hrel := relu_inner_sub_eq_of_actInd_eq (X i j)
      (W_curr r) (asyncDropStep η M a X y W_curr W_del r) hact_eq.symm
    have hdiff : W_curr r - asyncDropStep η M a X y W_curr W_del r =
        η • aggSurrogateGrad M a X y W_del r := by rw [asyncDropStep_def]; abel
    rw [hrel, hdiff, real_inner_smul_right]
    ring
  have hint_term : ∀ (i : Fin n) (j : Fin p) (r : Fin m), Integrable (fun M : Fin S → Fin m → ℝ ↦
      a r j * ⟪X i j, aggSurrogateGrad M a X y W_del r⟫ * actInd (X i j) (W_curr r)) μ := by
    intro i j r
    have h1 : Integrable (fun M ↦ ⟪X i j, aggSurrogateGrad M a X y W_del r⟫) μ :=
      (innerSL ℝ (X i j)).integrable_comp (hint_g r)
    exact (h1.const_mul (a r j)).mul_const (actInd (X i j) (W_curr r))
  have hint_I1 := integrable_stepI1 (S := S) ξ η a X y R W₀ W_curr W_del
  ext i
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have hproj : (∫ M, stepI1 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) ∂μ) i =
      ∫ M, stepI1 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) i ∂μ :=
    (proj.integral_comp_comm hint_I1).symm
  rw [hproj, integral_congr_ae (hae_coord i), integral_const_mul,
    integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum _ fun r _ ↦ hint_term i j r]
  have hswap_r : ∀ j : Fin p,
      (∫ M, ∑ r ∈ actStableSet (X i j) R W₀,
        a r j * ⟪X i j, aggSurrogateGrad M a X y W_del r⟫ * actInd (X i j) (W_curr r) ∂μ) =
      ∑ r ∈ actStableSet (X i j) R W₀, ∫ M,
        a r j * ⟪X i j, aggSurrogateGrad M a X y W_del r⟫ * actInd (X i j) (W_curr r) ∂μ :=
    fun j ↦ integral_finsetSum _ fun r _ ↦ hint_term i j r
  simp_rw [hswap_r]
  have hinner : ∀ (j : Fin p) (r : Fin m),
      (∫ M, a r j * ⟪X i j, aggSurrogateGrad M a X y W_del r⟫ * actInd (X i j) (W_curr r) ∂μ) =
        activeProb (ξ : ℝ) S *
          (a r j * ⟪X i j, unscaledFullGrad (ξ : ℝ) a X y W_curr r⟫ * actInd (X i j) (W_curr r)) +
        (1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S *
          (a r j * ⟪X i j, epsVec a X W_curr r⟫ * actInd (X i j) (W_curr r)) +
        activeProb (ξ : ℝ) S * (a r j * ⟪X i j, unscaledFullGrad (ξ : ℝ) a X y W_del r -
          unscaledFullGrad (ξ : ℝ) a X y W_curr r⟫ * actInd (X i j) (W_curr r)) +
        (1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S *
          (a r j * ⟪X i j, epsVec a X W_del r - epsVec a X W_curr r⟫ *
            actInd (X i j) (W_curr r)) := by
    intro j r
    have heq_in : ∀ M : Fin S → Fin m → ℝ,
        a r j * ⟪X i j, aggSurrogateGrad M a X y W_del r⟫ * actInd (X i j) (W_curr r) =
          (a r j * actInd (X i j) (W_curr r)) * ⟪X i j, aggSurrogateGrad M a X y W_del r⟫ := by
      intro M; ring
    simp_rw [heq_in]
    have hcomm : ∫ M, ⟪X i j, aggSurrogateGrad M a X y W_del r⟫ ∂μ =
        ⟪X i j, ∫ M, aggSurrogateGrad M a X y W_del r ∂μ⟫ :=
      (innerSL ℝ (X i j)).integral_comp_comm (hint_g r)
    rw [integral_const_mul, hcomm, integral_aggSurrogateGrad]
    simp only [inner_add_right, real_inner_smul_right]
    have hsplit_g : ⟪X i j, ∑ i' : Fin n, ∑ j' : Fin p,
          (a r j' * (predVec (ξ : ℝ) a X W_del i' - y i') * actInd (X i' j') (W_del r)) •
            X i' j'⟫ =
        ⟪X i j, unscaledFullGrad (ξ : ℝ) a X y W_curr r⟫ +
          ⟪X i j, unscaledFullGrad (ξ : ℝ) a X y W_del r -
            unscaledFullGrad (ξ : ℝ) a X y W_curr r⟫ := by
      rw [← inner_add_right, add_sub_cancel]; rfl
    have hsplit_e : ⟪X i j, epsVec a X W_del r⟫ =
        ⟪X i j, epsVec a X W_curr r⟫ + ⟪X i j, epsVec a X W_del r - epsVec a X W_curr r⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hsplit_g, hsplit_e]
    ring
  have hsum_j : ∀ j : Fin p,
      (∑ r ∈ actStableSet (X i j) R W₀, ∫ M,
          a r j * ⟪X i j, aggSurrogateGrad M a X y W_del r⟫ * actInd (X i j) (W_curr r) ∂μ) =
        activeProb (ξ : ℝ) S * (∑ r ∈ actStableSet (X i j) R W₀,
          a r j * ⟪X i j, unscaledFullGrad (ξ : ℝ) a X y W_curr r⟫ * actInd (X i j) (W_curr r)) +
        (1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S * (∑ r ∈ actStableSet (X i j) R W₀,
          a r j * ⟪X i j, epsVec a X W_curr r⟫ * actInd (X i j) (W_curr r)) +
        activeProb (ξ : ℝ) S * (∑ r ∈ actStableSet (X i j) R W₀,
          a r j * ⟪X i j, unscaledFullGrad (ξ : ℝ) a X y W_del r -
            unscaledFullGrad (ξ : ℝ) a X y W_curr r⟫ * actInd (X i j) (W_curr r)) +
        (1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S * (∑ r ∈ actStableSet (X i j) R W₀,
          a r j * ⟪X i j, epsVec a X W_del r - epsVec a X W_curr r⟫ *
            actInd (X i j) (W_curr r)) := by
    intro j
    rw [Finset.sum_congr rfl fun r _ ↦ hinner j r]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hntk : (∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
        a r j * ⟪X i j, unscaledFullGrad (ξ : ℝ) a X y W_curr r⟫ * actInd (X i j) (W_curr r)) =
      ((ntkMatrix a X W_curr - ntkFlipMatrix a X W₀ W_curr R).toEuclideanLin
        (predVec (ξ : ℝ) a X W_curr - y)) i := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      ntkMatrix_sub_ntkFlipMatrix_apply, PiLp.sub_apply]
    have hinner_u : ∀ (j : Fin p) (r : Fin m),
        a r j * ⟪X i j, unscaledFullGrad (ξ : ℝ) a X y W_curr r⟫ * actInd (X i j) (W_curr r) =
          ∑ i' : Fin n, ∑ j' : Fin p, a r j * a r j' * ⟪X i j, X i' j'⟫ *
            actInd (X i j) (W_curr r) * actInd (X i' j') (W_curr r) *
            (predVec (ξ : ℝ) a X W_curr i' - y i') := by
      intro j r
      rw [unscaledFullGrad_def, inner_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [inner_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [real_inner_smul_right]; ring
    simp_rw [hinner_u]
    calc
      ∑ j : Fin p, ∑ _r ∈ actStableSet (X i j) R W₀, ∑ i' : Fin n, ∑ j' : Fin p,
          a _r j * a _r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W_curr _r) *
            actInd (X i' j') (W_curr _r) * (predVec (ξ : ℝ) a X W_curr i' - y i')
        = ∑ j : Fin p, ∑ i' : Fin n, ∑ _r ∈ actStableSet (X i j) R W₀, ∑ j' : Fin p,
            a _r j * a _r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W_curr _r) *
              actInd (X i' j') (W_curr _r) * (predVec (ξ : ℝ) a X W_curr i' - y i') :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i' : Fin n, ∑ j : Fin p, ∑ j' : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
            a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W_curr r) *
              actInd (X i' j') (W_curr r) * (predVec (ξ : ℝ) a X W_curr i' - y i') := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i' : Fin n, (∑ j : Fin p, ∑ j' : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
            a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W_curr r) *
              actInd (X i' j') (W_curr r)) * (predVec (ξ : ℝ) a X W_curr i' - y i') := by
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [Finset.sum_mul]
  calc
    (ξ : ℝ) * η * ∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀, ∫ M,
        a r j * ⟪X i j, aggSurrogateGrad M a X y W_del r⟫ * actInd (X i j) (W_curr r) ∂μ
      = (ξ : ℝ) * η * ∑ j : Fin p, (activeProb (ξ : ℝ) S * (∑ r ∈ actStableSet (X i j) R W₀,
            a r j * ⟪X i j, unscaledFullGrad (ξ : ℝ) a X y W_curr r⟫ *
              actInd (X i j) (W_curr r)) +
          (1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S * (∑ r ∈ actStableSet (X i j) R W₀,
            a r j * ⟪X i j, epsVec a X W_curr r⟫ * actInd (X i j) (W_curr r)) +
          activeProb (ξ : ℝ) S * (∑ r ∈ actStableSet (X i j) R W₀,
            a r j * ⟪X i j, unscaledFullGrad (ξ : ℝ) a X y W_del r -
              unscaledFullGrad (ξ : ℝ) a X y W_curr r⟫ * actInd (X i j) (W_curr r)) +
          (1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S * (∑ r ∈ actStableSet (X i j) R W₀,
            a r j * ⟪X i j, epsVec a X W_del r - epsVec a X W_curr r⟫ *
              actInd (X i j) (W_curr r))) := by
          rw [Finset.sum_congr rfl fun j _ ↦ hsum_j j]
    _ = (((ξ : ℝ) * activeProb (ξ : ℝ) S * η) •
            ((ntkMatrix a X W_curr - ntkFlipMatrix a X W₀ W_curr R).toEuclideanLin
              (predVec (ξ : ℝ) a X W_curr - y)) +
          gamma1 (ξ : ℝ) S η a X R W₀ W_curr +
          gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del +
          gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del) i := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, gamma1_apply, gamma2_apply, gamma3_apply]
          rw [← hntk]
          ring

lemma norm_eucl_le_sqrt_mul {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i : Fin n, |v i| ≤ B) : ‖v‖ ≤ Real.sqrt n * B := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt n * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin n, ‖v i‖ ^ 2 ≤ ∑ _i : Fin n, B ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (Real.sqrt n * B) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma sum_actStableSet_inner_le {n m p d : ℕ} {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (R : ℝ)
    (W₀ W_curr : Fin m → EuclideanSpace ℝ (Fin d))
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    |∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
        a r j * ⟪X i j, v r⟫ * actInd (X i j) (W_curr r)| ≤
      (Real.sqrt m)⁻¹ * ∑ r : Fin m, ‖v r‖ := by
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg m))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
  calc
    |∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
        a r j * ⟪X i j, v r⟫ * actInd (X i j) (W_curr r)|
      ≤ ∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
          |a r j| * |⟪X i j, v r⟫| * |actInd (X i j) (W_curr r)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun r _ ↦ by rw [abs_mul, abs_mul])
    _ ≤ ∑ _j : Fin p, ∑ r : Fin m, ((p : ℝ) * Real.sqrt m)⁻¹ * ‖v r‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ by positivity) |>.trans (Finset.sum_le_sum fun r _ ↦ ?_)
          rw [ha.abs_eq r j, one_div]
          calc
            ((p : ℝ) * Real.sqrt m)⁻¹ * |⟪X i j, v r⟫| * |actInd (X i j) (W_curr r)|
              ≤ ((p : ℝ) * Real.sqrt m)⁻¹ * (‖X i j‖ * ‖v r‖) * 1 := by
                  gcongr
                  · exact abs_real_inner_le_norm _ _
                  · exact abs_actInd_le_one _ _
            _ ≤ ((p : ℝ) * Real.sqrt m)⁻¹ * (1 * ‖v r‖) * 1 := by gcongr; exact hX i j
            _ = ((p : ℝ) * Real.sqrt m)⁻¹ * ‖v r‖ := by ring
    _ = (Real.sqrt m)⁻¹ * ∑ r : Fin m, ‖v r‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          rw [← mul_assoc]
          congr 1
          field_simp [hp_ne]

/-- Euclidean norm bound on $\boldsymbol{\gamma}_{1,t}$:
$\|\boldsymbol{\gamma}_{1,t}\|_2 \le \xi (1 - \xi) \theta |\eta| \frac{n\sqrt{n}}{m}
\|\mathbf{W}_t\|_F$. -/
theorem norm_gamma1_le {n S m p d : ℕ} (ξ : I) (η : ℝ) {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (R : ℝ)
    (W₀ W_curr : Fin m → EuclideanSpace ℝ (Fin d)) :
    ‖gamma1 (ξ : ℝ) S η a X R W₀ W_curr‖ ≤
      Real.sqrt n * ((ξ : ℝ) * (1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S * |η| *
        ((n : ℝ) / m * weightsFrobNorm W_curr)) := by
  have hξ0 : 0 ≤ (ξ : ℝ) := ξ.2.1
  have hθ0 : 0 ≤ activeProb (ξ : ℝ) S := activeProb_nonneg ξ.2.1 ξ.2.2 S
  have h1ξ : 0 ≤ 1 - (ξ : ℝ) := sub_nonneg.mpr ξ.2.2
  have hwf : 0 ≤ weightsFrobNorm W_curr := weightsFrobNorm_nonneg W_curr
  refine norm_eucl_le_sqrt_mul _ (by positivity) fun i ↦ ?_
  rw [gamma1_apply, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hξ0 h1ξ) hθ0)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp [Finset.eq_empty_of_isEmpty, weightsFrobNorm_def]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmpos)).ne'
  calc
    |∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
        a r j * ⟪X i j, epsVec a X W_curr r⟫ * actInd (X i j) (W_curr r)|
      ≤ (Real.sqrt m)⁻¹ * ∑ r : Fin m, ‖epsVec a X W_curr r‖ :=
          sum_actStableSet_inner_le ha hX R W₀ W_curr (epsVec a X W_curr) i
    _ ≤ (Real.sqrt m)⁻¹ * ∑ r : Fin m, ((n : ℝ) / m * ‖W_curr r‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ norm_epsVec_le ha hX W_curr r)
            (inv_nonneg.mpr (Real.sqrt_nonneg m))
    _ = (Real.sqrt m)⁻¹ * ((n : ℝ) / m) * ∑ r : Fin m, ‖W_curr r‖ := by
          rw [← Finset.mul_sum]; ring
    _ ≤ (Real.sqrt m)⁻¹ * ((n : ℝ) / m) * (Real.sqrt m * weightsFrobNorm W_curr) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun r : Fin m ↦ ‖W_curr r‖)
          have hsq : (∑ r : Fin m, ‖W_curr r‖) ^ 2 ≤
              (Real.sqrt m * weightsFrobNorm W_curr) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), weightsFrobNorm_sq]
            simpa using hcs
          exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hwf) hsq
    _ = (n : ℝ) / m * weightsFrobNorm W_curr := by field_simp [hsm_ne]

/-- Euclidean norm bound on $\boldsymbol{\gamma}_{2,t}$ using flip-set sparsity $P_{ij}^\perp$
and Frobenius weight staleness $\|\mathbf{W}_{\mathrm{del}} - \mathbf{W}_{\mathrm{curr}}\|_F$:
$\|\boldsymbol{\gamma}_{2,t}\|_2 \le \xi^2 \theta |\eta| n \sqrt{n} \|\mathbf{W}_{\mathrm{del}} -
\mathbf{W}_{\mathrm{curr}}\|_F + \xi \theta |\eta| \frac{n B}{m}
\|\mathbf{u}_{\mathrm{curr}} - \mathbf{y}\|_2$. -/
theorem norm_gamma2_le {n S m p d : ℕ} (ξ : I) (η : ℝ) {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (y : EuclideanSpace ℝ (Fin n))
    (W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) {R B : ℝ} (hB : 0 ≤ B)
    (hW_curr : ∀ r : Fin m, ‖W_curr r - W₀ r‖ ≤ R)
    (hW_del : ∀ r : Fin m, ‖W_del r - W₀ r‖ ≤ R)
    (hflip : ∀ (i : Fin n) (j : Fin p), ((actFlipSet (X i j) R W₀).card : ℝ) ≤ B) :
    ‖gamma2 (ξ : ℝ) S η a X y R W₀ W_curr W_del‖ ≤
      Real.sqrt n * ((ξ : ℝ) ^ 2 * activeProb (ξ : ℝ) S * |η| * (n : ℝ) *
          weightsFrobNorm (fun r ↦ W_del r - W_curr r) +
        (ξ : ℝ) * activeProb (ξ : ℝ) S * |η| * (B / m) * Real.sqrt n *
          ‖predVec (ξ : ℝ) a X W_curr - y‖) := by
  have hξ0 : 0 ≤ (ξ : ℝ) := ξ.2.1
  have hθ0 : 0 ≤ activeProb (ξ : ℝ) S := activeProb_nonneg ξ.2.1 ξ.2.2 S
  have hwf : 0 ≤ weightsFrobNorm (fun r ↦ W_del r - W_curr r) := weightsFrobNorm_nonneg _
  refine norm_eucl_le_sqrt_mul _ (by positivity) fun i ↦ ?_
  rw [gamma2_apply, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hξ0 hθ0)]
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp [Finset.eq_empty_of_isEmpty, weightsFrobNorm_def]
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero, mul_zero]; positivity
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
  have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmpos)).ne'
  have hdiff_r : ∀ r : Fin m,
      ‖unscaledFullGrad (ξ : ℝ) a X y W_del r - unscaledFullGrad (ξ : ℝ) a X y W_curr r‖ ≤
        ∑ i' : Fin n, ∑ j' : Fin p, ((p : ℝ) * Real.sqrt m)⁻¹ *
          (|predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i'| +
            |predVec (ξ : ℝ) a X W_curr i' - y i'| *
              |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)|) := by
    intro r
    simp only [unscaledFullGrad_def, ← Finset.sum_sub_distrib, ← sub_smul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j' _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs]
    have hsplit : (a r j' * (predVec (ξ : ℝ) a X W_del i' - y i') * actInd (X i' j') (W_del r) -
          a r j' * (predVec (ξ : ℝ) a X W_curr i' - y i') * actInd (X i' j') (W_curr r)) =
        a r j' * ((predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i') *
          actInd (X i' j') (W_del r) + (predVec (ξ : ℝ) a X W_curr i' - y i') *
            (actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r))) := by ring
    rw [hsplit, abs_mul, ha.abs_eq r j', one_div]
    calc
      ((p : ℝ) * Real.sqrt m)⁻¹ * |(predVec (ξ : ℝ) a X W_del i' -
            predVec (ξ : ℝ) a X W_curr i') * actInd (X i' j') (W_del r) +
          (predVec (ξ : ℝ) a X W_curr i' - y i') *
            (actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r))| * ‖X i' j'‖
        ≤ ((p : ℝ) * Real.sqrt m)⁻¹ *
            (|predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i'| *
                |actInd (X i' j') (W_del r)| +
              |predVec (ξ : ℝ) a X W_curr i' - y i'| *
                |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)|) * 1 := by
            gcongr
            · exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            · exact hX i' j'
      _ ≤ ((p : ℝ) * Real.sqrt m)⁻¹ *
            (|predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i'| * 1 +
              |predVec (ξ : ℝ) a X W_curr i' - y i'| *
                |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)|) * 1 := by
            gcongr; exact abs_actInd_le_one _ _
      _ = ((p : ℝ) * Real.sqrt m)⁻¹ *
            (|predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i'| +
              |predVec (ξ : ℝ) a X W_curr i' - y i'| *
                |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)|) := by ring
  have hsum_r : (Real.sqrt m)⁻¹ * ∑ r : Fin m,
      ‖unscaledFullGrad (ξ : ℝ) a X y W_del r - unscaledFullGrad (ξ : ℝ) a X y W_curr r‖ ≤
      (ξ : ℝ) * (n : ℝ) * weightsFrobNorm (fun r ↦ W_del r - W_curr r) +
        (B / m) * Real.sqrt n * ‖predVec (ξ : ℝ) a X W_curr - y‖ := by
    have hsplit_sum : ∑ r : Fin m,
        ‖unscaledFullGrad (ξ : ℝ) a X y W_del r - unscaledFullGrad (ξ : ℝ) a X y W_curr r‖ ≤
        (∑ r : Fin m, ∑ i' : Fin n, ∑ j' : Fin p, ((p : ℝ) * Real.sqrt m)⁻¹ *
          |predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i'|) +
        ∑ i' : Fin n, ∑ j' : Fin p, ∑ r : Fin m, ((p : ℝ) * Real.sqrt m)⁻¹ *
          (|predVec (ξ : ℝ) a X W_curr i' - y i'| *
            |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)|) := by
      calc
        ∑ r : Fin m, ‖unscaledFullGrad (ξ : ℝ) a X y W_del r -
            unscaledFullGrad (ξ : ℝ) a X y W_curr r‖
          ≤ ∑ r : Fin m, ∑ i' : Fin n, ∑ j' : Fin p, ((p : ℝ) * Real.sqrt m)⁻¹ *
              (|predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i'| +
                |predVec (ξ : ℝ) a X W_curr i' - y i'| *
                  |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)|) :=
              Finset.sum_le_sum fun r _ ↦ hdiff_r r
        _ = (∑ r : Fin m, ∑ i' : Fin n, ∑ j' : Fin p, ((p : ℝ) * Real.sqrt m)⁻¹ *
              |predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i'|) +
            ∑ r : Fin m, ∑ i' : Fin n, ∑ j' : Fin p, ((p : ℝ) * Real.sqrt m)⁻¹ *
              (|predVec (ξ : ℝ) a X W_curr i' - y i'| *
                |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)|) := by
              simp only [mul_add, Finset.sum_add_distrib]
        _ = _ := by
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm
    have hpred_norm := norm_predVec_sub_le (ξ : ℝ) ha hX W_del W_curr
    have hu_l1 : ∀ u : EuclideanSpace ℝ (Fin n), ∑ i' : Fin n, |u i'| ≤ Real.sqrt n * ‖u‖ := by
      intro u
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i' : Fin n ↦ |u i'|)
      have hsq : (∑ i' : Fin n, |u i'|) ^ 2 ≤ (Real.sqrt n * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs, sq_abs] using hcs
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hpart1 : (Real.sqrt m)⁻¹ * (∑ r : Fin m, ∑ i' : Fin n, ∑ j' : Fin p,
        ((p : ℝ) * Real.sqrt m)⁻¹ *
          |predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i'|) ≤
        (ξ : ℝ) * (n : ℝ) * weightsFrobNorm (fun r ↦ W_del r - W_curr r) := by
      have hsimpl : (Real.sqrt m)⁻¹ * (∑ r : Fin m, ∑ i' : Fin n, ∑ j' : Fin p,
          ((p : ℝ) * Real.sqrt m)⁻¹ *
            |predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i'|) =
          ∑ i' : Fin n, |predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i'| := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        field_simp [hp_ne, hsm_ne, hm_ne]
        rw [Real.sq_sqrt (Nat.cast_nonneg m)]
      rw [hsimpl]
      calc
        ∑ i' : Fin n, |predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i'|
          ≤ Real.sqrt n * ‖predVec (ξ : ℝ) a X W_del - predVec (ξ : ℝ) a X W_curr‖ :=
              hu_l1 (predVec (ξ : ℝ) a X W_del - predVec (ξ : ℝ) a X W_curr)
        _ ≤ Real.sqrt n * (Real.sqrt n * |(ξ : ℝ)| *
              weightsFrobNorm (fun r ↦ W_del r - W_curr r)) :=
              mul_le_mul_of_nonneg_left hpred_norm (Real.sqrt_nonneg n)
        _ = (ξ : ℝ) * (n : ℝ) * weightsFrobNorm (fun r ↦ W_del r - W_curr r) := by
              rw [abs_of_nonneg ξ.2.1]
              ring_nf
              rw [Real.sq_sqrt (Nat.cast_nonneg n)]
              ring
    have hpart2 : (Real.sqrt m)⁻¹ * (∑ i' : Fin n, ∑ j' : Fin p, ∑ r : Fin m,
        ((p : ℝ) * Real.sqrt m)⁻¹ * (|predVec (ξ : ℝ) a X W_curr i' - y i'| *
          |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)|)) ≤
        (B / m) * Real.sqrt n * ‖predVec (ξ : ℝ) a X W_curr - y‖ := by
      have hflip_i : ∀ (i' : Fin n) (j' : Fin p),
          ∑ r : Fin m, |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)| ≤ B := by
        intro i' j'
        have hzero : ∑ r ∈ actStableSet (X i' j') R W₀,
            |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)| = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hnc : ¬ actChangeEvent (X i' j') R (W₀ r) := mem_actStableSet.mp hr
          rw [actInd_eq_of_not_actChangeEvent hnc (hW_del r),
            actInd_eq_of_not_actChangeEvent hnc (hW_curr r), sub_self, abs_zero]
        rw [← actStableSet_union_actFlipSet (X i' j') R W₀,
          Finset.sum_union (actStableSet_disjoint_actFlipSet _ _ _), hzero, zero_add]
        calc
          ∑ r ∈ actFlipSet (X i' j') R W₀,
              |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)|
            ≤ ∑ _r ∈ actFlipSet (X i' j') R W₀, (1 : ℝ) := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                have h1 := actInd_nonneg (X i' j') (W_del r)
                have h2 := actInd_le_one (X i' j') (W_del r)
                have h3 := actInd_nonneg (X i' j') (W_curr r)
                have h4 := actInd_le_one (X i' j') (W_curr r)
                exact abs_le.mpr ⟨by linarith, by linarith⟩
          _ = ((actFlipSet (X i' j') R W₀).card : ℝ) := by simp
          _ ≤ B := hflip i' j'
      calc
        (Real.sqrt m)⁻¹ * ∑ i' : Fin n, ∑ j' : Fin p, ∑ r : Fin m,
            ((p : ℝ) * Real.sqrt m)⁻¹ * (|predVec (ξ : ℝ) a X W_curr i' - y i'| *
              |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)|)
          ≤ (Real.sqrt m)⁻¹ * ∑ i' : Fin n, ∑ _j' : Fin p,
              ((p : ℝ) * Real.sqrt m)⁻¹ * (|predVec (ξ : ℝ) a X W_curr i' - y i'| * B) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i' _ ↦
                Finset.sum_le_sum fun j' _ ↦ ?_) (by positivity)
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hflip_i i' j')
                (abs_nonneg _)) (by positivity)
        _ = (B / m) * ∑ i' : Fin n, |predVec (ξ : ℝ) a X W_curr i' - y i'| := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← Finset.mul_sum, ← Finset.sum_mul]
              field_simp [hp_ne, hsm_ne, hm_ne]
              rw [Real.sq_sqrt (Nat.cast_nonneg m)]; ring
        _ ≤ (B / m) * (Real.sqrt n * ‖predVec (ξ : ℝ) a X W_curr - y‖) :=
              mul_le_mul_of_nonneg_left (hu_l1 (predVec (ξ : ℝ) a X W_curr - y)) (by positivity)
        _ = (B / m) * Real.sqrt n * ‖predVec (ξ : ℝ) a X W_curr - y‖ := by ring
    calc
      (Real.sqrt m)⁻¹ * ∑ r : Fin m, ‖unscaledFullGrad (ξ : ℝ) a X y W_del r -
          unscaledFullGrad (ξ : ℝ) a X y W_curr r‖
        ≤ (Real.sqrt m)⁻¹ * ((∑ r : Fin m, ∑ i' : Fin n, ∑ j' : Fin p,
            ((p : ℝ) * Real.sqrt m)⁻¹ *
              |predVec (ξ : ℝ) a X W_del i' - predVec (ξ : ℝ) a X W_curr i'|) +
            ∑ i' : Fin n, ∑ j' : Fin p, ∑ r : Fin m, ((p : ℝ) * Real.sqrt m)⁻¹ *
              (|predVec (ξ : ℝ) a X W_curr i' - y i'| *
                |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)|)) :=
            mul_le_mul_of_nonneg_left hsplit_sum (by positivity)
      _ ≤ _ := by rw [mul_add]; exact add_le_add hpart1 hpart2
  calc
    (ξ : ℝ) * activeProb (ξ : ℝ) S * |η| *
        |∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
          a r j * ⟪X i j, unscaledFullGrad (ξ : ℝ) a X y W_del r -
            unscaledFullGrad (ξ : ℝ) a X y W_curr r⟫ * actInd (X i j) (W_curr r)|
      ≤ (ξ : ℝ) * activeProb (ξ : ℝ) S * |η| *
          ((Real.sqrt m)⁻¹ * ∑ r : Fin m, ‖unscaledFullGrad (ξ : ℝ) a X y W_del r -
            unscaledFullGrad (ξ : ℝ) a X y W_curr r‖) :=
          mul_le_mul_of_nonneg_left (sum_actStableSet_inner_le ha hX R W₀ W_curr _ i)
            (by positivity)
    _ ≤ (ξ : ℝ) * activeProb (ξ : ℝ) S * |η| *
          ((ξ : ℝ) * (n : ℝ) * weightsFrobNorm (fun r ↦ W_del r - W_curr r) +
            (B / m) * Real.sqrt n * ‖predVec (ξ : ℝ) a X W_curr - y‖) :=
          mul_le_mul_of_nonneg_left hsum_r (by positivity)
    _ = _ := by ring

/-- Euclidean norm bound on $\boldsymbol{\gamma}_{3,t}$:
$\|\boldsymbol{\gamma}_{3,t}\|_2 \le \xi (1 - \xi) \theta |\eta| \frac{n\sqrt{n}}{m}
\left(\|\mathbf{W}_{\mathrm{del}} - \mathbf{W}_{\mathrm{curr}}\|_F +
\|\mathbf{W}_{\mathrm{curr}}\|_F\right)$. -/
theorem norm_gamma3_le {n S m p d : ℕ} (ξ : I) (η : ℝ) {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (R : ℝ)
    (W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) :
    ‖gamma3 (ξ : ℝ) S η a X R W₀ W_curr W_del‖ ≤
      Real.sqrt n * ((ξ : ℝ) * (1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S * |η| *
        ((n : ℝ) / m * weightsFrobNorm (fun r ↦ W_del r - W_curr r) +
          (n : ℝ) / m * weightsFrobNorm W_curr)) := by
  have hξ0 : 0 ≤ (ξ : ℝ) := ξ.2.1
  have hθ0 : 0 ≤ activeProb (ξ : ℝ) S := activeProb_nonneg ξ.2.1 ξ.2.2 S
  have h1ξ : 0 ≤ 1 - (ξ : ℝ) := sub_nonneg.mpr ξ.2.2
  have hwf1 : 0 ≤ weightsFrobNorm (fun r ↦ W_del r - W_curr r) := weightsFrobNorm_nonneg _
  have hwf2 : 0 ≤ weightsFrobNorm W_curr := weightsFrobNorm_nonneg _
  refine norm_eucl_le_sqrt_mul _ (by positivity) fun i ↦ ?_
  rw [gamma3_apply, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hξ0 h1ξ) hθ0)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp [Finset.eq_empty_of_isEmpty, weightsFrobNorm_def]
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · calc
      |∑ j : Fin 0, ∑ r ∈ actStableSet (X i j) R W₀,
          a r j * ⟪X i j, epsVec a X W_del r - epsVec a X W_curr r⟫ *
            actInd (X i j) (W_curr r)|
        = 0 := by simp
      _ ≤ (n : ℝ) / m * weightsFrobNorm (fun r ↦ W_del r - W_curr r) +
            (n : ℝ) / m * weightsFrobNorm W_curr := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
  have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmpos)).ne'
  have heps_diff : ∀ r : Fin m, ‖epsVec a X W_del r - epsVec a X W_curr r‖ ≤
      (n : ℝ) / m * (‖W_del r - W_curr r‖ + ‖W_curr r‖) := by
    intro r
    simp only [epsVec_def, ← Finset.sum_sub_distrib, ← sub_smul]
    calc
      ‖∑ i' : Fin n, ∑ j' : Fin p,
          (a r j' * epsHat a X W_del r i' * actInd (X i' j') (W_del r) -
            a r j' * epsHat a X W_curr r i' * actInd (X i' j') (W_curr r)) • X i' j'‖
        ≤ ∑ i' : Fin n, ∑ j' : Fin p,
            ‖(a r j' * epsHat a X W_del r i' * actInd (X i' j') (W_del r) -
              a r j' * epsHat a X W_curr r i' * actInd (X i' j') (W_curr r)) • X i' j'‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ ↦ norm_sum_le _ _)
      _ ≤ ∑ _i' : Fin n, ∑ _j' : Fin p, ((p : ℝ) * m)⁻¹ * (‖W_del r - W_curr r‖ + ‖W_curr r‖) := by
            refine Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j' _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hsplit : a r j' * epsHat a X W_del r i' * actInd (X i' j') (W_del r) -
                  a r j' * epsHat a X W_curr r i' * actInd (X i' j') (W_curr r) =
                a r j' * ((epsHat a X W_del r i' - epsHat a X W_curr r i') *
                  actInd (X i' j') (W_del r) + epsHat a X W_curr r i' *
                    (actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r))) := by
              ring
            have heps_hat_diff : |epsHat a X W_del r i' - epsHat a X W_curr r i'| ≤
                (Real.sqrt m)⁻¹ * ‖W_del r - W_curr r‖ := by
              rw [epsHat_def, epsHat_def, ← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc
                ∑ j'' : Fin p,
                    |a r j'' * relu ⟪X i' j'', W_del r⟫ - a r j'' * relu ⟪X i' j'', W_curr r⟫|
                  ≤ ∑ _j'' : Fin p, ((p : ℝ) * Real.sqrt m)⁻¹ * ‖W_del r - W_curr r‖ := by
                      refine Finset.sum_le_sum fun j'' _ ↦ ?_
                      rw [← mul_sub, abs_mul, ha.abs_eq r j'', one_div]
                      exact mul_le_mul_of_nonneg_left ((abs_relu_inner_sub_le (X i' j'') (W_del r)
                        (W_curr r)).trans (mul_le_of_le_one_left (norm_nonneg _) (hX i' j'')))
                        (by positivity)
                _ = (Real.sqrt m)⁻¹ * ‖W_del r - W_curr r‖ := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                      field_simp [hp_ne]
            rw [hsplit, abs_mul, ha.abs_eq r j', one_div]
            have hact_diff : |actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r)| ≤ 1 := by
              have h1 := actInd_nonneg (X i' j') (W_del r)
              have h2 := actInd_le_one (X i' j') (W_del r)
              have h3 := actInd_nonneg (X i' j') (W_curr r)
              have h4 := actInd_le_one (X i' j') (W_curr r)
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            calc
              ((p : ℝ) * Real.sqrt m)⁻¹ * |(epsHat a X W_del r i' - epsHat a X W_curr r i') *
                    actInd (X i' j') (W_del r) + epsHat a X W_curr r i' *
                    (actInd (X i' j') (W_del r) - actInd (X i' j') (W_curr r))| * ‖X i' j'‖
                ≤ ((p : ℝ) * Real.sqrt m)⁻¹ * ((Real.sqrt m)⁻¹ * ‖W_del r - W_curr r‖ * 1 +
                    (Real.sqrt m)⁻¹ * ‖W_curr r‖ * 1) * 1 := by
                    gcongr
                    · refine (abs_add_le _ _).trans ?_
                      rw [abs_mul, abs_mul]
                      exact add_le_add
                        (mul_le_mul heps_hat_diff (abs_actInd_le_one _ _) (abs_nonneg _)
                          (by positivity))
                        (mul_le_mul (abs_epsHat_le ha hX W_curr r i') hact_diff (abs_nonneg _)
                          (by positivity))
                    · exact hX i' j'
              _ = ((p : ℝ) * m)⁻¹ * (‖W_del r - W_curr r‖ + ‖W_curr r‖) := by
                    field_simp [hp_ne, hsm_ne, hm_ne]
                    rw [Real.sq_sqrt (Nat.cast_nonneg m)]
                    ring
      _ = (n : ℝ) / m * (‖W_del r - W_curr r‖ + ‖W_curr r‖) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hp_ne, hm_ne]
  have hcs_norm : ∀ v : Fin m → EuclideanSpace ℝ (Fin d),
      (Real.sqrt m)⁻¹ * ∑ r : Fin m, ‖v r‖ ≤ weightsFrobNorm v := fun v ↦ by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun r : Fin m ↦ ‖v r‖)
    have hsq : (∑ r : Fin m, ‖v r‖) ^ 2 ≤ (Real.sqrt m * weightsFrobNorm v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), weightsFrobNorm_sq]; simpa using hcs
    have hle := le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (weightsFrobNorm_nonneg v)) hsq
    calc
      (Real.sqrt m)⁻¹ * ∑ r : Fin m, ‖v r‖
        ≤ (Real.sqrt m)⁻¹ * (Real.sqrt m * weightsFrobNorm v) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = weightsFrobNorm v := by field_simp [hsm_ne]
  calc
    |∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
        a r j * ⟪X i j, epsVec a X W_del r - epsVec a X W_curr r⟫ * actInd (X i j) (W_curr r)|
      ≤ (Real.sqrt m)⁻¹ * ∑ r : Fin m, ‖epsVec a X W_del r - epsVec a X W_curr r‖ :=
          sum_actStableSet_inner_le ha hX R W₀ W_curr _ i
    _ ≤ (Real.sqrt m)⁻¹ * ∑ r : Fin m, ((n : ℝ) / m * (‖W_del r - W_curr r‖ + ‖W_curr r‖)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ heps_diff r) (by positivity)
    _ = (n : ℝ) / m * ((Real.sqrt m)⁻¹ * ∑ r : Fin m, ‖W_del r - W_curr r‖) +
          (n : ℝ) / m * ((Real.sqrt m)⁻¹ * ∑ r : Fin m, ‖W_curr r‖) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ (n : ℝ) / m * weightsFrobNorm (fun r ↦ W_del r - W_curr r) +
          (n : ℝ) / m * weightsFrobNorm W_curr :=
          add_le_add (mul_le_mul_of_nonneg_left (hcs_norm _) (by positivity))
            (mul_le_mul_of_nonneg_left (hcs_norm _) (by positivity))

end

end Papers.arxiv_2210_16105
