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

public import Papers.arxiv_2210_16105.MaskMoments

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Surrogate Prediction Bias, Variance, and Aggregated Gradient Bounds (`AsyncDrop`)

This module formalizes under standard Lean axioms the surrogate prediction expectation/variance
bounds and aggregated surrogate gradient expectation/norm estimates from Appendix D.4 of
arXiv:2210.16105 (v1).

## Main declarations

* `Papers.arxiv_2210_16105.epsHat` and `Papers.arxiv_2210_16105.epsVec`: surrogate expectation
  bias quantities $\hat{\epsilon}_{r,t}^{(i)}$ and $\boldsymbol{\epsilon}_{r,t}$, with bounds
  $|\hat{\epsilon}_{r,t}^{(i)}| \le m^{-1/2} \|\mathbf{w}_{r,t}\|_2$ and
  $\|\boldsymbol{\epsilon}_{r,t}\|_2 \le (n/m) \|\mathbf{w}_{r,t}\|_2$.
* `Papers.arxiv_2210_16105.integral_tildePred`,
  `Papers.arxiv_2210_16105.integral_aggSurrogateGrad`, and
  `Papers.arxiv_2210_16105.integral_aggSurrogateGrad_eq_fullGrad`: exact expectations
  $\mathbb{E}_{\mathbf{M}}[\tilde{u}_{r,t}^{(i)}]$ and
  $\mathbb{E}_{\mathbf{M}}[\mathbf{g}_{r,t}]$.
* `Papers.arxiv_2210_16105.surrogatePredVarBound` and
  `Papers.arxiv_2210_16105.integral_filterActiveInd_mul_norm_sq_tildePredVec_sub_predVec_le`:
  active-weighted variance bound on $\tilde{\mathbf{u}}_{r,t} - \mathbf{u}_t$.
* `Papers.arxiv_2210_16105.norm_aggSurrogateGrad_det_le_of_isBinaryMask`,
  `Papers.arxiv_2210_16105.integral_norm_aggSurrogateGrad_le`, and
  `Papers.arxiv_2210_16105.integral_norm_sq_aggSurrogateGrad_le`: deterministic worst-case
  norm bound and expected L1/L2 norm bounds on $\mathbf{g}_{r,t}$.

## Source correspondence

* Appendix D.4 (`AsyncDrop.tex`, lines 1254–1330): surrogate prediction expectation, bias vectors
  $\hat{\epsilon}_{r,t}^{(i)}$ and $\boldsymbol{\epsilon}_{r,t}$, variance of
  $\tilde{\mathbf{u}}_{r,t} - \mathbf{u}_t$, and bounds on $\mathbb{E}[\|\mathbf{g}_{r,t}\|_2]$
  and $\mathbb{E}[\|\mathbf{g}_{r,t}\|_2^2]$.

## Formalization Notes

* Appendix D.4 (`AsyncDrop.tex`, lines 1315–1329): $\mathbb{E}[\|\mathbf{g}_{r,t}\|_2]$ and
  $\mathbb{E}[\|\mathbf{g}_{r,t}\|_2^2]$ carry a single factor of $\theta$ (not $\theta^2$ or
  $\theta^3$) on the residual term $\|\mathbf{u}_t - \mathbf{y}\|_2$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-! ### Part 1: Surrogate Bias Vectors and Exact Surrogate Expectations -/

/-- Scalar surrogate expectation bias $\hat{\epsilon}_{r,t}^{(i)} =
\sum_{j=1}^p a_{r j} \sigma(\langle \hat{\mathbf{x}}_i^{(j)}, \mathbf{w}_r \rangle)$. -/
def epsHat {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) (i : Fin n) : ℝ :=
  ∑ j : Fin p, a r j * relu ⟪X i j, W r⟫

theorem epsHat_def {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) (i : Fin n) :
    epsHat a X W r i = ∑ j : Fin p, a r j * relu ⟪X i j, W r⟫ := rfl

theorem abs_epsHat_le {n m p d : ℕ} {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) (i : Fin n) :
    |epsHat a X W r i| ≤ (Real.sqrt m)⁻¹ * ‖W r‖ := by
  rw [epsHat_def]
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero]
    positivity
  have hle : |∑ j : Fin p, a r j * relu ⟪X i j, W r⟫| ≤
      ∑ _j : Fin p, ((p : ℝ) * Real.sqrt m)⁻¹ * ‖W r‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, ha.abs_eq r j, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      |relu ⟪X i j, W r⟫| ≤ ‖X i j‖ * ‖W r‖ := abs_relu_inner_le _ _
      _ ≤ 1 * ‖W r‖ := mul_le_mul_of_nonneg_right (hX i j) (norm_nonneg _)
      _ = ‖W r‖ := one_mul _
  refine hle.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
  field_simp [hp_ne]

/-- Surrogate gradient bias vector
$\boldsymbol{\epsilon}_{r,t} = \sum_{i=1}^n \sum_{j=1}^p a_{rj} \hat{\epsilon}_{r,t}^{(i)}
\hat{\mathbf{x}}_i^{(j)} \mathbb{I}\{\hat{\mathbf{x}}_i^{(j)}; \mathbf{w}_r\}$. -/
def epsVec {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin n, ∑ j : Fin p, (a r j * epsHat a X W r i * actInd (X i j) (W r)) • X i j

theorem epsVec_def {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    epsVec a X W r =
      ∑ i : Fin n, ∑ j : Fin p, (a r j * epsHat a X W r i * actInd (X i j) (W r)) • X i j :=
  rfl

theorem norm_epsVec_le {n m p d : ℕ} {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    ‖epsVec a X W r‖ ≤ (n : ℝ) / m * ‖W r‖ := by
  rw [epsVec_def]
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    positivity
  have hmpos : 0 < m := Fin.pos r
  have hle : ‖∑ i : Fin n, ∑ j : Fin p,
        (a r j * epsHat a X W r i * actInd (X i j) (W r)) • X i j‖ ≤
      ∑ _i : Fin n, ∑ _j : Fin p, ((p : ℝ) * Real.sqrt m)⁻¹ * ((Real.sqrt m)⁻¹ * ‖W r‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, ha.abs_eq r j, one_div]
    calc
      (((p : ℝ) * Real.sqrt m)⁻¹ * |epsHat a X W r i| * |actInd (X i j) (W r)|) * ‖X i j‖
        ≤ (((p : ℝ) * Real.sqrt m)⁻¹ * ((Real.sqrt m)⁻¹ * ‖W r‖) * 1) * 1 := by
            gcongr
            · exact abs_epsHat_le ha hX W r i
            · exact abs_actInd_le_one _ _
            · exact hX i j
      _ = ((p : ℝ) * Real.sqrt m)⁻¹ * ((Real.sqrt m)⁻¹ * ‖W r‖) := by ring
  refine hle.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmpos)).ne'
  field_simp [hp_ne, hsm_ne, hm_ne]
  rw [Real.sq_sqrt (Nat.cast_nonneg m)]
  ring

private lemma measurable_tildePred {n S m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (W : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m) (i : Fin n) :
    Measurable (fun M : Fin S → Fin m → ℝ ↦ tildePred M a X W r i) := by
  have heq : (fun M : Fin S → Fin m → ℝ ↦ tildePred M a X W r i) =
      fun M ↦ ∑ r' : Fin m, ∑ j : Fin p,
        mixingCoeff M r r' * a r' j * relu ⟪X i j, W r'⟫ :=
    funext fun M ↦ tildePred_eq_sum_mixingCoeff M a X W r i
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun r' _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_mixingCoeff r r').mul_const _).mul_const _

/-- Exact surrogate prediction expectation:
$\mathbb{E}_{\mathbf{M}}[\tilde{u}_r^{(i)}] =
\theta u^{(i)} + (1 - \xi) \theta \hat{\epsilon}_r^{(i)}$. -/
theorem integral_tildePred {n S m p d : ℕ} (ξ : I) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) (i : Fin n) :
    ∫ M, tildePred M a X W r i ∂(stepMaskMeasure S m ξ) =
      activeProb (ξ : ℝ) S * scaledCnnOutput (ξ : ℝ) a W (X i) +
        (1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S * epsHat a X W r i := by
  set μ := stepMaskMeasure S m ξ
  let c : Fin m → ℝ := fun r' ↦ ∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫
  have hexp : ∀ M : Fin S → Fin m → ℝ,
      tildePred M a X W r i = ∑ r' : Fin m, mixingCoeff M r r' * c r' := fun M ↦ by
    rw [tildePred_eq_sum_mixingCoeff]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    dsimp [c]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_r' : ∀ r' : Fin m,
      Integrable (fun M : Fin S → Fin m → ℝ ↦ mixingCoeff M r r' * c r') μ := fun r' ↦ by
    refine Integrable.of_bound (((measurable_mixingCoeff r r').mul_const _).aestronglyMeasurable)
      |c r'| ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_mixingCoeff_le_one_of_isBinaryMask hM r r')
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun r' _ ↦ hint_r' r']
  have hterm : ∀ r' : Fin m,
      ∫ M, mixingCoeff M r r' * c r' ∂μ =
        if r' = r then activeProb (ξ : ℝ) S * c r else (ξ : ℝ) * activeProb (ξ : ℝ) S * c r' := by
    intro r'
    rw [integral_mul_const]
    split_ifs with h
    · subst h; rw [integral_mixingCoeff_self]
    · rw [integral_mixingCoeff_of_ne S m ξ (Ne.symm h)]
  simp_rw [hterm]
  have hsum_ite : ∑ r' : Fin m,
      (if r' = r then activeProb (ξ : ℝ) S * c r else (ξ : ℝ) * activeProb (ξ : ℝ) S * c r') =
      activeProb (ξ : ℝ) S * c r +
        ∑ r' ∈ Finset.univ.erase r, (ξ : ℝ) * activeProb (ξ : ℝ) S * c r' := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [ite_true]
    congr 1
    refine Finset.sum_congr rfl fun r' hr' ↦ ?_
    simp [Finset.ne_of_mem_erase hr']
  rw [hsum_ite]
  have hfull : scaledCnnOutput (ξ : ℝ) a W (X i) = ∑ r' : Fin m, (ξ : ℝ) * c r' := by
    rw [scaledCnnOutput_eq_sum]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    dsimp [c]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit := Finset.add_sum_erase Finset.univ (fun r' ↦ (ξ : ℝ) * activeProb (ξ : ℝ) S * c r')
    (Finset.mem_univ r)
  have hsum_er : ∑ r' ∈ Finset.univ.erase r, (ξ : ℝ) * activeProb (ξ : ℝ) S * c r' =
      activeProb (ξ : ℝ) S * scaledCnnOutput (ξ : ℝ) a W (X i) -
        (ξ : ℝ) * activeProb (ξ : ℝ) S * c r := by
    have heq : ∑ r' : Fin m, (ξ : ℝ) * activeProb (ξ : ℝ) S * c r' =
        activeProb (ξ : ℝ) S * scaledCnnOutput (ξ : ℝ) a W (X i) := by
      rw [hfull, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r' _ ↦ by ring
    linarith
  rw [hsum_er, show c r = epsHat a X W r i from rfl]
  ring

private lemma integrable_filterActiveInd {S m : ℕ} (ξ : I) (r : Fin m) :
    Integrable (fun M : Fin S → Fin m → ℝ ↦ filterActiveInd M r) (stepMaskMeasure S m ξ) := by
  refine Integrable.of_bound (measurable_filterActiveInd r).aestronglyMeasurable 1 ?_
  filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
  rw [Real.norm_of_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)]
  exact filterActiveInd_le_one M r

/-- Exact aggregated surrogate gradient expectation (division-free form valid for all
$\xi \in [0, 1]$). -/
theorem integral_aggSurrogateGrad {n S m p d : ℕ} (ξ : I) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    ∫ M, aggSurrogateGrad M a X y W r ∂(stepMaskMeasure S m ξ) =
      activeProb (ξ : ℝ) S • ∑ i : Fin n, ∑ j : Fin p,
        (a r j * (predVec (ξ : ℝ) a X W i - y i) * actInd (X i j) (W r)) • X i j +
      ((1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S) • epsVec a X W r := by
  set μ := stepMaskMeasure S m ξ
  have hae : (fun M : Fin S → Fin m → ℝ ↦ aggSurrogateGrad M a X y W r) =ᵐ[μ]
      fun M ↦ ∑ i : Fin n, ∑ j : Fin p,
        (a r j * (tildePred M a X W r i - filterActiveInd M r * y i) * actInd (X i j) (W r)) •
          X i j := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    exact aggSurrogateGrad_eq_sum_tildePred hM a X y W r
  rw [integral_congr_ae hae]
  have hint_ij : ∀ (i : Fin n) (j : Fin p), Integrable (fun M : Fin S → Fin m → ℝ ↦
      (a r j * (tildePred M a X W r i - filterActiveInd M r * y i) *
        actInd (X i j) (W r)) • X i j) μ := by
    intro i j
    have hm_scal : Measurable (fun M : Fin S → Fin m → ℝ ↦
        a r j * (tildePred M a X W r i - filterActiveInd M r * y i) * actInd (X i j) (W r)) :=
      (((measurable_tildePred a X W r i).sub
        ((measurable_filterActiveInd r).mul_const _)).const_mul _).mul_const _
    let B : ℝ := ∑ r' : Fin m, ∑ j' : Fin p, |a r' j'| * |relu ⟪X i j', W r'⟫|
    have htilde_b : ∀ M : Fin S → Fin m → ℝ, IsBinaryMask M →
        |tildePred M a X W r i| ≤ B := fun M hM ↦ by
      rw [tildePred_eq_sum_mixingCoeff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ ↦ ?_))
      rw [abs_mul, abs_mul]
      calc
        |mixingCoeff M r r'| * |a r' j'| * |relu ⟪X i j', W r'⟫|
          ≤ 1 * |a r' j'| * |relu ⟪X i j', W r'⟫| := by
              gcongr; exact abs_mixingCoeff_le_one_of_isBinaryMask hM r r'
        _ = |a r' j'| * |relu ⟪X i j', W r'⟫| := by ring
    refine Integrable.of_bound (hm_scal.smul_const (X i j)).aestronglyMeasurable
      (|a r j| * (B + |y i|) * ‖X i j‖) ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
    have hact : |actInd (X i j) (W r)| ≤ 1 := abs_actInd_le_one _ _
    have hdiff : |tildePred M a X W r i - filterActiveInd M r * y i| ≤ B + |y i| := by
      have hsub := abs_sub (tildePred M a X W r i) (filterActiveInd M r * y i)
      have hfi : |filterActiveInd M r| ≤ 1 := by
        rw [abs_of_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)]
        exact filterActiveInd_le_one M r
      have hy : |filterActiveInd M r * y i| ≤ |y i| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hfi
      linarith [htilde_b M hM]
    calc
      |a r j| * |tildePred M a X W r i - filterActiveInd M r * y i| *
          |actInd (X i j) (W r)| * ‖X i j‖
        ≤ |a r j| * (B + |y i|) * 1 * ‖X i j‖ := by gcongr
      _ = |a r j| * (B + |y i|) * ‖X i j‖ := by ring
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  have hint_tilde :
      ∀ i : Fin n, Integrable (fun M : Fin S → Fin m → ℝ ↦ tildePred M a X W r i) μ := by
    intro i
    let B : ℝ := ∑ r' : Fin m, ∑ j' : Fin p, |a r' j'| * |relu ⟪X i j', W r'⟫|
    refine Integrable.of_bound (measurable_tildePred a X W r i).aestronglyMeasurable B ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rw [Real.norm_eq_abs, tildePred_eq_sum_mixingCoeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ ↦ ?_))
    rw [abs_mul, abs_mul]
    calc
      |mixingCoeff M r r'| * |a r' j'| * |relu ⟪X i j', W r'⟫|
        ≤ 1 * |a r' j'| * |relu ⟪X i j', W r'⟫| := by
            gcongr; exact abs_mixingCoeff_le_one_of_isBinaryMask hM r r'
      _ = |a r' j'| * |relu ⟪X i j', W r'⟫| := by ring
  have hint_ind : Integrable (fun M : Fin S → Fin m → ℝ ↦ filterActiveInd M r) μ :=
    integrable_filterActiveInd ξ r
  have hcoord : ∀ (i : Fin n) (j : Fin p),
      (∫ M, (a r j * (tildePred M a X W r i - filterActiveInd M r * y i) *
          actInd (X i j) (W r)) • X i j ∂μ) =
        (activeProb (ξ : ℝ) S * (a r j * (predVec (ξ : ℝ) a X W i - y i) * actInd (X i j) (W r))) •
          X i j +
        ((1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S *
          (a r j * epsHat a X W r i * actInd (X i j) (W r))) • X i j := by
    intro i j
    rw [integral_smul_const, integral_mul_const, integral_const_mul,
      integral_sub (hint_tilde i) (hint_ind.mul_const (y i)), integral_mul_const,
      integral_tildePred, integral_filterActiveInd]
    rw [← add_smul]
    congr 1
    simp only [predVec_apply]
    ring
  calc
    ∑ i : Fin n, ∫ M, ∑ j : Fin p,
        (a r j * (tildePred M a X W r i - filterActiveInd M r * y i) *
          actInd (X i j) (W r)) • X i j ∂μ
      = ∑ i : Fin n, ∑ j : Fin p, ∫ M,
          (a r j * (tildePred M a X W r i - filterActiveInd M r * y i) *
            actInd (X i j) (W r)) • X i j ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j
    _ = ∑ i : Fin n, ∑ j : Fin p,
          ((activeProb (ξ : ℝ) S *
              (a r j * (predVec (ξ : ℝ) a X W i - y i) * actInd (X i j) (W r))) • X i j +
            ((1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S *
              (a r j * epsHat a X W r i * actInd (X i j) (W r))) • X i j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcoord i j
    _ = (∑ i : Fin n, ∑ j : Fin p,
            (activeProb (ξ : ℝ) S *
              (a r j * (predVec (ξ : ℝ) a X W i - y i) * actInd (X i j) (W r))) • X i j) +
          ∑ i : Fin n, ∑ j : Fin p,
            ((1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S *
              (a r j * epsHat a X W r i * actInd (X i j) (W r))) • X i j := by
          simp_rw [Finset.sum_add_distrib]
    _ = activeProb (ξ : ℝ) S • ∑ i : Fin n, ∑ j : Fin p,
            (a r j * (predVec (ξ : ℝ) a X W i - y i) * actInd (X i j) (W r)) • X i j +
          ((1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S) • epsVec a X W r := by
          rw [epsVec_def, Finset.smul_sum, Finset.smul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]

theorem integral_aggSurrogateGrad_eq_fullGrad {n S m p d : ℕ} (ξ : I) (hξ : (ξ : ℝ) ≠ 0)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    ∫ M, aggSurrogateGrad M a X y W r ∂(stepMaskMeasure S m ξ) =
      ((ξ : ℝ)⁻¹ * activeProb (ξ : ℝ) S) • fullGrad (ξ : ℝ) a X y W r +
        ((1 - (ξ : ℝ)) * activeProb (ξ : ℝ) S) • epsVec a X W r := by
  rw [integral_aggSurrogateGrad, fullGrad_def, smul_smul]
  congr 1
  have hcoef : (ξ : ℝ)⁻¹ * activeProb (ξ : ℝ) S * (ξ : ℝ) = activeProb (ξ : ℝ) S := by
    field_simp [hξ]
  rw [hcoef]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ring

/-! ### Part 2: Surrogate Prediction Variance and Aggregated Gradient Norm Bounds -/

/-- Explicit upper bound on the active-weighted surrogate prediction variance
$\mathbb{E}_{\mathbf{M}}[N_{r,t}^\perp \|\tilde{\mathbf{u}}_{r,t} - \mathbf{u}_t\|_2^2]$:
$4 n \kappa^2 \cdot \mathrm{surrogateMixVarBound}(\xi, S) +
(1 - \xi)^2 \theta \frac{n}{m} (2 B_{\mathrm{row}} + 2 R^2)$. -/
def surrogatePredVarBound (m n S : ℕ) (ξ κ R Brow : ℝ) : ℝ :=
  4 * (n : ℝ) * κ ^ 2 * surrogateMixVarBound ξ S +
    (1 - ξ) ^ 2 * activeProb ξ S * ((n : ℝ) / m) * (2 * Brow + 2 * R ^ 2)

theorem surrogatePredVarBound_def (m n S : ℕ) (ξ κ R Brow : ℝ) :
    surrogatePredVarBound m n S ξ κ R Brow =
      4 * (n : ℝ) * κ ^ 2 * surrogateMixVarBound ξ S +
        (1 - ξ) ^ 2 * activeProb ξ S * ((n : ℝ) / m) * (2 * Brow + 2 * R ^ 2) := rfl

theorem surrogatePredVarBound_nonneg {m n S : ℕ} {ξ κ R Brow : ℝ}
    (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hBrow : 0 ≤ Brow) :
    0 ≤ surrogatePredVarBound m n S ξ κ R Brow := by
  rw [surrogatePredVarBound_def]
  exact add_nonneg (mul_nonneg (by positivity) (surrogateMixVarBound_nonneg hξ₀ hξ₁ S))
    (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
      (activeProb_nonneg hξ₀ hξ₁ S)) (by positivity)) (by positivity))

@[simp] theorem surrogatePredVarBound_one (m n S : ℕ) (κ R Brow : ℝ) :
    surrogatePredVarBound m n S 1 κ R Brow = 0 := by
  simp [surrogatePredVarBound_def]

private lemma sum_sq_filter_relu_le {n m p d : ℕ} (hmpos : 0 < m) (hppos : 0 < p)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {W₀ W : Fin m → EuclideanSpace ℝ (Fin d)} {κ R : ℝ} (hW : ∀ r : Fin m, ‖W r - W₀ r‖ ≤ R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2) :
    ∑ r' : Fin m, ∑ i : Fin n, (∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫) ^ 2 ≤
      4 * (n : ℝ) * κ ^ 2 := by
  have hc_bound : ∀ (r' : Fin m) (i : Fin n),
      (∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫) ^ 2 ≤
        ((m : ℝ) * p)⁻¹ * ∑ j : Fin p, ⟪X i j, W r'⟫ ^ 2 := by
    intro r' i
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : Fin p ↦ a r' j * relu ⟪X i j, W r'⟫)
    have hcard : ((Finset.univ : Finset (Fin p)).card : ℝ) = p := by simp
    rw [hcard] at hcs
    calc
      (∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫) ^ 2
        ≤ (p : ℝ) * ∑ j : Fin p, (a r' j * relu ⟪X i j, W r'⟫) ^ 2 := hcs
      _ ≤ (p : ℝ) * ∑ j : Fin p, ((p : ℝ) ^ 2 * m)⁻¹ * ⟪X i j, W r'⟫ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg p)
          rw [mul_pow, ha.sq_eq r' j, one_div]
          exact mul_le_mul_of_nonneg_left (relu_sq_le_sq _) (inv_nonneg.mpr (by positivity))
      _ = ((m : ℝ) * p)⁻¹ * ∑ j : Fin p, ⟪X i j, W r'⟫ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc]
          congr 1
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
          field_simp [hp_ne, hm_ne]
  have hpert : ∀ (r' : Fin m) (i : Fin n) (j : Fin p),
      ⟪X i j, W r'⟫ ^ 2 ≤ 2 * ⟪X i j, W₀ r'⟫ ^ 2 + 2 * R ^ 2 := by
    intro r' i j
    have hsplit_in : ⟪X i j, W r'⟫ = ⟪X i j, W₀ r'⟫ + ⟪X i j, W r' - W₀ r'⟫ := by
      rw [inner_sub_right]; ring
    have hbd : |⟪X i j, W r' - W₀ r'⟫| ≤ R :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hX i j)).trans (hW r'))
    have hsq_bd : ⟪X i j, W r' - W₀ r'⟫ ^ 2 ≤ R ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd 2
    rw [hsplit_in]
    nlinarith [sq_nonneg (⟪X i j, W₀ r'⟫ - ⟪X i j, W r' - W₀ r'⟫)]
  calc
    ∑ r' : Fin m, ∑ i : Fin n, (∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫) ^ 2
      ≤ ∑ r' : Fin m, ∑ i : Fin n, (((m : ℝ) * p)⁻¹ * ∑ j : Fin p, ⟪X i j, W r'⟫ ^ 2) :=
          Finset.sum_le_sum fun r' _ ↦ Finset.sum_le_sum fun i _ ↦ hc_bound r' i
    _ = ((m : ℝ) * p)⁻¹ * ∑ r' : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W r'⟫ ^ 2 := by
          simp_rw [← Finset.mul_sum]
    _ ≤ ((m : ℝ) * p)⁻¹ * ∑ r' : Fin m, ∑ i : Fin n, ∑ j : Fin p,
          (2 * ⟪X i j, W₀ r'⟫ ^ 2 + 2 * R ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r' _ ↦ Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ hpert r' i j) (inv_nonneg.mpr (by positivity))
    _ = ((m : ℝ) * p)⁻¹ *
          (2 * (∑ r' : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r'⟫ ^ 2) +
            2 * m * n * p * R ^ 2) := by
          congr 1
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
    _ ≤ ((m : ℝ) * p)⁻¹ * (4 * m * n * p * κ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by positivity))
    _ = 4 * (n : ℝ) * κ ^ 2 := by
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
          field_simp [hp_ne, hm_ne]

/-- Active-weighted surrogate prediction discrepancy variance bound
(Appendix D.4, lines 1296–1310). -/
theorem integral_filterActiveInd_mul_norm_sq_tildePredVec_sub_predVec_le {n S m p d : ℕ}
    (ξ : I) {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {W₀ W : Fin m → EuclideanSpace ℝ (Fin d)} {κ R Brow : ℝ} (hBrow : 0 ≤ Brow)
    (hW : ∀ r : Fin m, ‖W r - W₀ r‖ ≤ R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hrow : ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow) (r : Fin m) :
    ∫ M, filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ^ 2
        ∂(stepMaskMeasure S m ξ) ≤
      surrogatePredVarBound m n S (ξ : ℝ) κ R Brow := by
  set μ := stepMaskMeasure S m ξ
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · have hzero : ∀ M : Fin S → Fin m → ℝ,
        tildePredVec M a X W r - predVec (ξ : ℝ) a X W = 0 := fun M ↦ by
      ext i
      simp [tildePredVec_apply, tildePred_def, subnetOutput_def, predVec_apply,
        scaledCnnOutput_def, cnnOutput_def]
    simp_rw [hzero, norm_zero, zero_pow two_ne_zero, mul_zero, integral_zero]
    exact surrogatePredVarBound_nonneg ξ.2.1 ξ.2.2 hBrow
  have hmpos : 0 < m := Fin.pos r
  let c : Fin m → Fin n → ℝ := fun r' i ↦ ∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫
  have hae_sq : (fun M : Fin S → Fin m → ℝ ↦
        filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ^ 2) =ᵐ[μ]
      fun M ↦ ∑ i : Fin n, ∑ r' : Fin m, ∑ r'' : Fin m,
        (centeredMix (ξ : ℝ) r r' M * centeredMix (ξ : ℝ) r r'' M) * (c r' i * c r'' i) := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rw [EuclideanSpace.norm_sq_eq]
    have hnorm : ∑ i : Fin n, ‖(tildePredVec M a X W r - predVec (ξ : ℝ) a X W) i‖ ^ 2 =
        ∑ i : Fin n, (tildePred M a X W r i - predVec (ξ : ℝ) a X W i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfac : filterActiveInd M r * (tildePred M a X W r i - predVec (ξ : ℝ) a X W i) ^ 2 =
        (filterActiveInd M r * (tildePred M a X W r i - predVec (ξ : ℝ) a X W i)) ^ 2 := by
      rcases filterActiveInd_eq_zero_or_one hM r with h0 | h1
      · simp [h0]
      · simp [h1]
    have hlin : filterActiveInd M r * (tildePred M a X W r i - predVec (ξ : ℝ) a X W i) =
        ∑ r' : Fin m, centeredMix (ξ : ℝ) r r' M * c r' i := by
      have hsub : tildePred M a X W r i - predVec (ξ : ℝ) a X W i =
          ∑ r' : Fin m, (mixingCoeff M r r' - (ξ : ℝ)) * c r' i := by
        rw [tildePred_eq_sum_mixingCoeff, predVec_apply, scaledCnnOutput_eq_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        dsimp [c]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r' _ ↦ by rw [centeredMix_def]; ring
    rw [hfac, hlin, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r'' _ ↦ by ring
  have hint_term : ∀ (i : Fin n) (r' r'' : Fin m), Integrable (fun M : Fin S → Fin m → ℝ ↦
      (centeredMix (ξ : ℝ) r r' M * centeredMix (ξ : ℝ) r r'' M) * (c r' i * c r'' i)) μ := by
    intro i r' r''
    refine Integrable.of_bound (((measurable_centeredMix _ r r').mul
      (measurable_centeredMix _ r r'')).mul_const _).aestronglyMeasurable |c r' i * c r'' i| ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (abs_centeredMix_le_of_isBinaryMask ξ.2.1 ξ.2.2 hM r r')).trans
        (abs_centeredMix_le_of_isBinaryMask ξ.2.1 ξ.2.2 hM r r''))
  rw [integral_congr_ae hae_sq, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun r' _ ↦ integrable_finsetSum Finset.univ fun r'' _ ↦
      hint_term i r' r'']
  have hcollapse : ∀ i : Fin n,
      (∫ M, ∑ r' : Fin m, ∑ r'' : Fin m,
          (centeredMix (ξ : ℝ) r r' M * centeredMix (ξ : ℝ) r r'' M) * (c r' i * c r'' i) ∂μ) =
        ∑ r' : Fin m, (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * (c r' i) ^ 2 := by
    intro i
    rw [integral_finsetSum Finset.univ fun r' _ ↦
      integrable_finsetSum Finset.univ fun r'' _ ↦ hint_term i r' r'']
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun r'' _ ↦ hint_term i r' r'']
    have hdiag : ∀ r'' : Fin m,
        (∫ M, (centeredMix (ξ : ℝ) r r' M * centeredMix (ξ : ℝ) r r'' M) *
            (c r' i * c r'' i) ∂μ) =
          if r'' = r' then (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * (c r' i) ^ 2 else 0 := by
      intro r''
      rw [integral_mul_const]
      split_ifs with h
      · subst h; simp only [← sq]
      · rw [integral_centeredMix_mul_of_ne S m ξ r (Ne.symm h), zero_mul]
    simp_rw [hdiag]; simp
  simp_rw [hcollapse]
  rw [Finset.sum_comm]
  have hsplit : ∑ r' : Fin m, ∑ i : Fin n,
        (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * (c r' i) ^ 2 =
      ((1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S) * ∑ i : Fin n, (c r i) ^ 2 +
        ∑ r' ∈ Finset.univ.erase r,
          (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * ∑ i : Fin n, (c r' i) ^ 2 := by
    have hadd := Finset.add_sum_erase Finset.univ (fun r' ↦
        (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * ∑ i : Fin n, (c r' i) ^ 2)
      (Finset.mem_univ r)
    have hr_eq : (∫ M, (centeredMix (ξ : ℝ) r r M) ^ 2 ∂μ) =
        (1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S := integral_sq_centeredMix_self S m ξ r
    have hpull : ∀ r' : Fin m,
        ∑ i : Fin n, (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * (c r' i) ^ 2 =
          (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * ∑ i : Fin n, (c r' i) ^ 2 := fun r' ↦ by
      rw [Finset.mul_sum]
    simp_rw [hpull]
    rw [← hadd, hr_eq]
  have hrow_pert : ∀ i : Fin n, (c r i) ^ 2 ≤ ((m : ℝ) * p)⁻¹ * (p * (2 * Brow + 2 * R ^ 2)) := by
    intro i
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : Fin p ↦ a r j * relu ⟪X i j, W r⟫)
    have hcard : ((Finset.univ : Finset (Fin p)).card : ℝ) = p := by simp
    rw [hcard] at hcs
    calc
      (c r i) ^ 2 ≤ (p : ℝ) * ∑ j : Fin p, (a r j * relu ⟪X i j, W r⟫) ^ 2 := hcs
      _ ≤ (p : ℝ) * ∑ j : Fin p, ((p : ℝ) ^ 2 * m)⁻¹ * ⟪X i j, W r⟫ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg p)
          rw [mul_pow, ha.sq_eq r j, one_div]
          exact mul_le_mul_of_nonneg_left (relu_sq_le_sq _) (inv_nonneg.mpr (by positivity))
      _ = ((m : ℝ) * p)⁻¹ * ∑ j : Fin p, ⟪X i j, W r⟫ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc]
          congr 1
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
          field_simp [hp_ne, hm_ne]
      _ ≤ ((m : ℝ) * p)⁻¹ * ∑ _j : Fin p, (2 * Brow + 2 * R ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
            (inv_nonneg.mpr (by positivity))
          have hsplit_in : ⟪X i j, W r⟫ = ⟪X i j, W₀ r⟫ + ⟪X i j, W r - W₀ r⟫ := by
            rw [inner_sub_right]; ring
          have hbd1 : |⟪X i j, W₀ r⟫| ≤ ‖W₀ r‖ :=
            (abs_real_inner_le_norm _ _).trans
              ((mul_le_of_le_one_left (norm_nonneg _) (hX i j)).trans le_rfl)
          have hbd2 : |⟪X i j, W r - W₀ r⟫| ≤ R :=
            (abs_real_inner_le_norm _ _).trans
              ((mul_le_of_le_one_left (norm_nonneg _) (hX i j)).trans (hW r))
          have hsq1 : ⟪X i j, W₀ r⟫ ^ 2 ≤ Brow := by
            have := pow_le_pow_left₀ (abs_nonneg _) hbd1 2
            simpa [sq_abs] using this.trans (hrow r)
          have hsq2 : ⟪X i j, W r - W₀ r⟫ ^ 2 ≤ R ^ 2 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd2 2
          rw [hsplit_in]
          nlinarith [sq_nonneg (⟪X i j, W₀ r⟫ - ⟪X i j, W r - W₀ r⟫)]
      _ = ((m : ℝ) * p)⁻¹ * (p * (2 * Brow + 2 * R ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiag_bound : ((1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S) * ∑ i : Fin n, (c r i) ^ 2 ≤
      (1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S * ((n : ℝ) / m) * (2 * Brow + 2 * R ^ 2) := by
    have hc1 : 0 ≤ (1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S :=
      mul_nonneg (sq_nonneg _) (activeProb_nonneg ξ.2.1 ξ.2.2 S)
    have hsum_cr : ∑ i : Fin n, (c r i) ^ 2 ≤ ((n : ℝ) / m) * (2 * Brow + 2 * R ^ 2) := by
      calc
        ∑ i : Fin n, (c r i) ^ 2
          ≤ ∑ _i : Fin n, (((m : ℝ) * p)⁻¹ * (p * (2 * Brow + 2 * R ^ 2))) :=
              Finset.sum_le_sum fun i _ ↦ hrow_pert i
        _ = (n : ℝ) * (((m : ℝ) * p)⁻¹ * (p * (2 * Brow + 2 * R ^ 2))) := by simp
        _ = ((n : ℝ) / m) * (2 * Brow + 2 * R ^ 2) := by
              have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
              have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
              field_simp [hp_ne, hm_ne]
    nlinarith
  have hoff_bound : ∑ r' ∈ Finset.univ.erase r,
        (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * ∑ i : Fin n, (c r' i) ^ 2 ≤
      4 * (n : ℝ) * κ ^ 2 * surrogateMixVarBound (ξ : ℝ) S := by
    calc
      ∑ r' ∈ Finset.univ.erase r,
          (∫ M, (centeredMix (ξ : ℝ) r r' M) ^ 2 ∂μ) * ∑ i : Fin n, (c r' i) ^ 2
        ≤ ∑ r' ∈ Finset.univ.erase r,
            surrogateMixVarBound (ξ : ℝ) S * ∑ i : Fin n, (c r' i) ^ 2 := by
            refine Finset.sum_le_sum fun r' hr' ↦ mul_le_mul_of_nonneg_right ?_
              (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
            exact integral_sq_centeredMix_of_ne_le S m ξ (Finset.ne_of_mem_erase hr').symm
      _ ≤ surrogateMixVarBound (ξ : ℝ) S * ∑ r' : Fin m, ∑ i : Fin n, (c r' i) ^ 2 := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (surrogateMixVarBound_nonneg ξ.2.1 ξ.2.2 S)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      _ ≤ surrogateMixVarBound (ξ : ℝ) S * (4 * (n : ℝ) * κ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (sum_sq_filter_relu_le hmpos hppos ha hX hW hinner)
              (surrogateMixVarBound_nonneg ξ.2.1 ξ.2.2 S)
      _ = 4 * (n : ℝ) * κ ^ 2 * surrogateMixVarBound (ξ : ℝ) S := by ring
  rw [hsplit, surrogatePredVarBound_def]
  linarith

private lemma norm_aggSurrogateGrad_le_sqrt_mul_add_of_isBinaryMask {n S m p d : ℕ}
    {M : Fin S → Fin m → ℝ} (hM : IsBinaryMask M) {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) (v : EuclideanSpace ℝ (Fin n)) :
    ‖aggSurrogateGrad M a X y W r‖ ≤
      Real.sqrt ((n : ℝ) / m) * filterActiveInd M r *
        (‖tildePredVec M a X W r - v‖ + ‖v - y‖) := by
  rcases filterActiveInd_eq_zero_or_one hM r with h0 | h1
  · rw [aggSurrogateGrad_eq_zero_of_filterActiveInd_eq_zero M a X y W h0, h0, norm_zero,
      mul_zero, zero_mul]
  rw [aggSurrogateGrad_eq_sum_tildePred hM a X y W r, h1]
  simp only [one_mul, mul_one]
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    positivity
  have hsum_abs : ∀ u : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, |u i| ≤ Real.sqrt n * ‖u‖ := by
    intro u
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦ |u i|)
    have hcard : ((Finset.univ : Finset (Fin n)).card : ℝ) = n := by simp
    have hnorm : ∑ i : Fin n, |u i| ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [hcard, hnorm] at hcs
    have hsq : (∑ i : Fin n, |u i|) ^ 2 ≤ (Real.sqrt n * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; exact hcs
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  calc
    ‖∑ i : Fin n, ∑ j : Fin p,
        (a r j * (tildePred M a X W r i - y i) * actInd (X i j) (W r)) • X i j‖
      ≤ ∑ i : Fin n, ∑ j : Fin p,
          |a r j| * |tildePred M a X W r i - y i| * |actInd (X i j) (W r)| * ‖X i j‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
    _ ≤ ∑ i : Fin n, ∑ _j : Fin p,
          ((p : ℝ) * Real.sqrt m)⁻¹ * (|tildePred M a X W r i - v i| + |v i - y i|) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [ha.abs_eq r j, one_div]
          have htri : |tildePred M a X W r i - y i| ≤
              |tildePred M a X W r i - v i| + |v i - y i| := abs_sub_le _ _ _
          have h1' : |actInd (X i j) (W r)| ≤ 1 := abs_actInd_le_one _ _
          calc
            ((p : ℝ) * Real.sqrt m)⁻¹ * |tildePred M a X W r i - y i| *
                |actInd (X i j) (W r)| * ‖X i j‖
              ≤ ((p : ℝ) * Real.sqrt m)⁻¹ * |tildePred M a X W r i - y i| * 1 * 1 := by
                  gcongr; exact hX i j
            _ ≤ ((p : ℝ) * Real.sqrt m)⁻¹ * (|tildePred M a X W r i - v i| + |v i - y i|) := by
                  rw [mul_one, mul_one]; exact mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (Real.sqrt m)⁻¹ *
          ((∑ i : Fin n, |tildePred M a X W r i - v i|) + ∑ i : Fin n, |v i - y i|) := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, Finset.sum_add_distrib]
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
          field_simp [hp_ne]
    _ ≤ (Real.sqrt m)⁻¹ * (Real.sqrt n * ‖tildePredVec M a X W r - v‖ + Real.sqrt n * ‖v - y‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg m))
          exact add_le_add
            (by simpa [tildePredVec_apply] using hsum_abs (tildePredVec M a X W r - v))
            (hsum_abs (v - y))
    _ = Real.sqrt ((n : ℝ) / m) * (‖tildePredVec M a X W r - v‖ + ‖v - y‖) := by
          rw [Real.sqrt_div (Nat.cast_nonneg n), div_eq_inv_mul]; ring

/-- Pointwise Euclidean norm bound on `aggSurrogateGrad` for any binary mask matrix $\mathbf{M}$
without requiring $\xi \ne 0$:
$\|\mathbf{g}_r\|_2 \le \sqrt{n / m} \, N_r^\perp
(\|\tilde{\mathbf{u}}_r - \mathbf{u}\|_2 + \|\mathbf{u} - \mathbf{y}\|_2)$. -/
theorem norm_aggSurrogateGrad_le_of_isBinaryMask {n S m p d : ℕ}
    {M : Fin S → Fin m → ℝ} (hM : IsBinaryMask M) (ξ : ℝ) {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    ‖aggSurrogateGrad M a X y W r‖ ≤
      Real.sqrt ((n : ℝ) / m) * filterActiveInd M r *
        (‖tildePredVec M a X W r - predVec ξ a X W‖ + ‖predVec ξ a X W - y‖) :=
  norm_aggSurrogateGrad_le_sqrt_mul_add_of_isBinaryMask hM ha hX y W r (predVec ξ a X W)

/-- Pointwise squared Euclidean norm bound on `aggSurrogateGrad` for any binary mask $\mathbf{M}$:
$\|\mathbf{g}_r\|_2^2 \le \frac{2n}{m} N_r^\perp
(\|\tilde{\mathbf{u}}_r - \mathbf{u}\|_2^2 + \|\mathbf{u} - \mathbf{y}\|_2^2)$. -/
theorem norm_sq_aggSurrogateGrad_le_of_isBinaryMask {n S m p d : ℕ}
    {M : Fin S → Fin m → ℝ} (hM : IsBinaryMask M) (ξ : ℝ) {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    ‖aggSurrogateGrad M a X y W r‖ ^ 2 ≤
      2 * ((n : ℝ) / m) * (filterActiveInd M r * ‖tildePredVec M a X W r - predVec ξ a X W‖ ^ 2 +
        filterActiveInd M r * ‖predVec ξ a X W - y‖ ^ 2) := by
  have h1 := norm_aggSurrogateGrad_le_of_isBinaryMask hM ξ ha hX y W r
  have hsq : ‖aggSurrogateGrad M a X y W r‖ ^ 2 ≤
      (Real.sqrt ((n : ℝ) / m) * filterActiveInd M r *
        (‖tildePredVec M a X W r - predVec ξ a X W‖ + ‖predVec ξ a X W - y‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine hsq.trans ?_
  have hfi : (filterActiveInd M r) ^ 2 = filterActiveInd M r := by
    rcases filterActiveInd_eq_zero_or_one hM r with h0 | h1'
    · simp [h0]
    · simp [h1']
  have hadd_sq : (‖tildePredVec M a X W r - predVec ξ a X W‖ + ‖predVec ξ a X W - y‖) ^ 2 ≤
      2 * ‖tildePredVec M a X W r - predVec ξ a X W‖ ^ 2 + 2 * ‖predVec ξ a X W - y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖tildePredVec M a X W r - predVec ξ a X W‖ - ‖predVec ξ a X W - y‖)]
  calc
    (Real.sqrt ((n : ℝ) / m) * filterActiveInd M r *
        (‖tildePredVec M a X W r - predVec ξ a X W‖ + ‖predVec ξ a X W - y‖)) ^ 2
      = ((n : ℝ) / m) * filterActiveInd M r *
          (‖tildePredVec M a X W r - predVec ξ a X W‖ + ‖predVec ξ a X W - y‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hfi]
    _ ≤ ((n : ℝ) / m) * filterActiveInd M r *
          (2 * ‖tildePredVec M a X W r - predVec ξ a X W‖ ^ 2 + 2 * ‖predVec ξ a X W - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hadd_sq
            (mul_nonneg (by positivity) (filterActiveInd_nonneg_of_isBinaryMask hM r))
    _ = 2 * ((n : ℝ) / m) * (filterActiveInd M r * ‖tildePredVec M a X W r - predVec ξ a X W‖ ^ 2 +
          filterActiveInd M r * ‖predVec ξ a X W - y‖ ^ 2) := by ring

/-- Deterministic worst-case surrogate gradient norm bound over ALL binary masks $\mathbf{M}$:
$\|\mathbf{g}_r(\mathbf{M})\|_2 \le 2 n \kappa + \frac{n}{\sqrt{m}} C$. Notice $\sqrt{m}$ cancels
the subnetwork prediction scale $2 \sqrt{m n} \kappa$, keeping step sizes independent of $m$. -/
theorem norm_aggSurrogateGrad_det_le_of_isBinaryMask {n S m p d : ℕ}
    {M : Fin S → Fin m → ℝ} (hM : IsBinaryMask M) {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    {W₀ W : Fin m → EuclideanSpace ℝ (Fin d)} {κ R : ℝ} (hκ₀ : 0 ≤ κ)
    (hW : ∀ r : Fin m, ‖W r - W₀ r‖ ≤ R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (r : Fin m) :
    ‖aggSurrogateGrad M a X y W r‖ ≤ 2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C := by
  have hbase := norm_aggSurrogateGrad_le_sqrt_mul_add_of_isBinaryMask hM ha hX y W r 0
  have hfi : filterActiveInd M r ≤ 1 := filterActiveInd_le_one M r
  have hfi0 : 0 ≤ filterActiveInd M r := filterActiveInd_nonneg_of_isBinaryMask hM r
  have hmpos : 0 < m := Fin.pos r
  have hy_norm : ‖y‖ ≤ Real.sqrt n * C := by
    have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt n * C) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc
        ∑ i : Fin n, ‖y i‖ ^ 2 ≤ ∑ _i : Fin n, C ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
        _ = (n : ℝ) * C ^ 2 := by simp
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have htp_norm : ‖tildePredVec M a X W r‖ ≤ 2 * Real.sqrt ((m : ℝ) * n) * κ := by
    rcases Nat.eq_zero_or_pos p with rfl | hppos
    · have hz : tildePredVec M a X W r = 0 := by
        ext i; simp [tildePredVec_apply, tildePred_def, subnetOutput_def]
      rw [hz, norm_zero]; positivity
    have hsq : ‖tildePredVec M a X W r‖ ^ 2 ≤ (2 * Real.sqrt ((m : ℝ) * n) * κ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin n, ‖tildePredVec M a X W r i‖ ^ 2 ≤
          (m : ℝ) * ∑ r' : Fin m, (∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫) ^ 2 := by
        intro i
        have heq : tildePredVec M a X W r i =
            ∑ r' : Fin m, mixingCoeff M r r' * ∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫ := by
          rw [tildePredVec_apply, tildePred_eq_sum_mixingCoeff]
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun r' : Fin m ↦ mixingCoeff M r r' * ∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫)
        have hcard : ((Finset.univ : Finset (Fin m)).card : ℝ) = m := by simp
        rw [Real.norm_eq_abs, sq_abs, heq]
        refine hcs.trans ?_
        rw [hcard]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r' _ ↦ ?_) (Nat.cast_nonneg m)
        rw [mul_pow]
        have hm1 : (mixingCoeff M r r') ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (abs_mixingCoeff_le_one_of_isBinaryMask hM r r')
        exact mul_le_of_le_one_left (sq_nonneg _) hm1
      calc
        ∑ i : Fin n, ‖tildePredVec M a X W r i‖ ^ 2
          ≤ ∑ i : Fin n, (m : ℝ) * ∑ r' : Fin m, (∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (m : ℝ) * ∑ r' : Fin m, ∑ i : Fin n,
              (∑ j : Fin p, a r' j * relu ⟪X i j, W r'⟫) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (m : ℝ) * (4 * (n : ℝ) * κ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (sum_sq_filter_relu_le hmpos hppos ha hX hW hinner) (Nat.cast_nonneg m)
        _ = (2 * Real.sqrt ((m : ℝ) * n) * κ) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  calc
    ‖aggSurrogateGrad M a X y W r‖
      ≤ Real.sqrt ((n : ℝ) / m) * filterActiveInd M r *
          (‖tildePredVec M a X W r - 0‖ + ‖0 - y‖) := hbase
    _ ≤ Real.sqrt ((n : ℝ) / m) * 1 * (2 * Real.sqrt ((m : ℝ) * n) * κ + Real.sqrt n * C) := by
          rw [sub_zero, zero_sub, norm_neg]
          gcongr
    _ = 2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C := by
          have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmpos)).ne'
          rw [Real.sqrt_div (Nat.cast_nonneg n), Real.sqrt_mul (Nat.cast_nonneg m)]
          field_simp [hsm_ne]
          rw [Real.sq_sqrt (Nat.cast_nonneg n)]
          ring

private lemma sq_integral_mul_le_integral_mul_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g h : Ω → ℝ} (hg : Integrable (fun ω ↦ (g ω) ^ 2) μ)
    (hgh : Integrable (fun ω ↦ g ω * h ω) μ)
    (hh : Integrable (fun ω ↦ (h ω) ^ 2) μ) :
    (∫ ω, g ω * h ω ∂μ) ^ 2 ≤ (∫ ω, (g ω) ^ 2 ∂μ) * ∫ ω, (h ω) ^ 2 ∂μ := by
  set A := ∫ ω, (g ω) ^ 2 ∂μ
  set B := ∫ ω, g ω * h ω ∂μ
  set C := ∫ ω, (h ω) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
    have hid : (fun ω ↦ (t * g ω - h ω) ^ 2) =
        fun ω ↦ t ^ 2 * (g ω) ^ 2 - 2 * t * (g ω * h ω) + (h ω) ^ 2 := by
      funext ω; ring
    have hint : ∫ ω, (t * g ω - h ω) ^ 2 ∂μ = t ^ 2 * A - 2 * t * B + C := calc
      ∫ ω, (t * g ω - h ω) ^ 2 ∂μ
        = ∫ ω, (t ^ 2 * (g ω) ^ 2 - 2 * t * (g ω * h ω)) + (h ω) ^ 2 ∂μ := by rw [hid]
      _ = (∫ ω, t ^ 2 * (g ω) ^ 2 - 2 * t * (g ω * h ω) ∂μ) + C :=
          integral_add ((hg.const_mul (t ^ 2)).sub (hgh.const_mul (2 * t))) hh
      _ = ((∫ ω, t ^ 2 * (g ω) ^ 2 ∂μ) - ∫ ω, 2 * t * (g ω * h ω) ∂μ) + C := by
          rw [integral_sub (hg.const_mul (t ^ 2)) (hgh.const_mul (2 * t))]
      _ = t ^ 2 * A - 2 * t * B + C := by
          rw [integral_const_mul, integral_const_mul]
    rw [← hint]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hne
      have hbad := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_sub] at hbad
      have hcalc : -(2 * ((C + 1) / (2 * B)) * B) + C = -1 := by field_simp [hne]; ring
      linarith
    rw [hB0, ← hA0, zero_pow two_ne_zero, zero_mul]
  · have hspec := hquad (B / A)
    have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc] at hspec
    have hle : B ^ 2 / A ≤ C := by linarith
    exact ((div_le_iff₀ hApos).mp hle).trans_eq (mul_comm C A)

private lemma aesm_tildePredVec_sub {n S m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    Measurable (fun M : Fin S → Fin m → ℝ ↦
        ‖tildePredVec M a X W r - predVec ξ a X W‖) ∧
      Measurable (fun M : Fin S → Fin m → ℝ ↦
        ‖aggSurrogateGrad M a X y W r‖) := by
  have hm_tp : Measurable (fun M : Fin S → Fin m → ℝ ↦
      ‖tildePredVec M a X W r - predVec ξ a X W‖) := by
    have heq : (fun M : Fin S → Fin m → ℝ ↦
          ‖tildePredVec M a X W r - predVec ξ a X W‖) =
        fun M ↦ Real.sqrt (∑ i : Fin n, (tildePred M a X W r i - predVec ξ a X W i) ^ 2) := by
      funext M
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_tildePred a X W r i).sub_const _).pow_const 2).sqrt
  have hm_g : Measurable (fun M : Fin S → Fin m → ℝ ↦ ‖aggSurrogateGrad M a X y W r‖) := by
    have hm_vec : Measurable (fun M : Fin S → Fin m → ℝ ↦ aggSurrogateGrad M a X y W r) := by
      simp only [aggSurrogateGrad_def, subnetGrad_def, subnetOutput_def]
      refine ((measurable_filterActiveInd r).div (measurable_filterNormalizer r)).smul
        (Finset.measurable_sum Finset.univ fun s _ ↦ ?_)
      refine (measurable_maskEntry s r).smul
        (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
      have hm_sub : Measurable (fun M : Fin S → Fin m → ℝ ↦
          (∑ r' : Fin m, ∑ j' : Fin p, M s r' * a r' j' * relu ⟪X i j', W r'⟫ - y i) *
            a r j * actInd (X i j) (W r)) :=
        (((Finset.measurable_sum Finset.univ fun r' _ ↦ Finset.measurable_sum Finset.univ fun j' _ ↦
          ((measurable_maskEntry s r').mul_const _).mul_const _).sub_const
            _).mul_const _).mul_const _
      exact hm_sub.smul_const (X i j)
    exact continuous_norm.measurable.comp hm_vec
  exact ⟨hm_tp, hm_g⟩

private lemma ae_norm_tildePredVec_sub_le {n S m p d : ℕ} (ξ : I) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (W : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m) :
    ∀ᵐ M ∂(stepMaskMeasure S m ξ), ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ≤
      Real.sqrt n * (∑ i : Fin n, ∑ r' : Fin m, ∑ j' : Fin p,
        |a r' j'| * |relu ⟪X i j', W r'⟫|) + ‖predVec (ξ : ℝ) a X W‖ := by
  filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
  have htilde_norm : ‖tildePredVec M a X W r‖ ≤
      Real.sqrt n * ∑ i : Fin n, ∑ r' : Fin m, ∑ j' : Fin p,
        |a r' j'| * |relu ⟪X i j', W r'⟫| := by
    have hsq : ‖tildePredVec M a X W r‖ ^ 2 ≤
        (Real.sqrt n * ∑ i : Fin n, ∑ r' : Fin m, ∑ j' : Fin p,
          |a r' j'| * |relu ⟪X i j', W r'⟫|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin n, ‖tildePredVec M a X W r i‖ ^ 2 ≤
          (∑ i' : Fin n, ∑ r' : Fin m, ∑ j' : Fin p,
            |a r' j'| * |relu ⟪X i' j', W r'⟫|) ^ 2 := by
        intro i
        have hi : ‖tildePredVec M a X W r i‖ ≤
            ∑ r' : Fin m, ∑ j' : Fin p, |a r' j'| * |relu ⟪X i j', W r'⟫| := by
          rw [Real.norm_eq_abs, tildePredVec_apply, tildePred_eq_sum_mixingCoeff]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ ↦ ?_))
          rw [abs_mul, abs_mul]
          calc
            |mixingCoeff M r r'| * |a r' j'| * |relu ⟪X i j', W r'⟫|
              ≤ 1 * |a r' j'| * |relu ⟪X i j', W r'⟫| := by
                  gcongr; exact abs_mixingCoeff_le_one_of_isBinaryMask hM r r'
            _ = |a r' j'| * |relu ⟪X i j', W r'⟫| := by rw [one_mul]
        have hi' := hi.trans (Finset.single_le_sum (f := fun i' : Fin n ↦
            ∑ r' : Fin m, ∑ j' : Fin p, |a r' j'| * |relu ⟪X i' j', W r'⟫|)
          (fun i' _ ↦ Finset.sum_nonneg fun r' _ ↦ Finset.sum_nonneg fun j' _ ↦
            mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ i))
        exact pow_le_pow_left₀ (norm_nonneg _) hi' 2
      calc
        ∑ i : Fin n, ‖tildePredVec M a X W r i‖ ^ 2
          ≤ ∑ _i : Fin n, (∑ i' : Fin n, ∑ r' : Fin m, ∑ j' : Fin p,
              |a r' j'| * |relu ⟪X i' j', W r'⟫|) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (Real.sqrt n * ∑ i' : Fin n, ∑ r' : Fin m, ∑ j' : Fin p,
              |a r' j'| * |relu ⟪X i' j', W r'⟫|) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hsum_nn : 0 ≤ Real.sqrt n * ∑ i : Fin n, ∑ r' : Fin m, ∑ j' : Fin p,
        |a r' j'| * |relu ⟪X i j', W r'⟫| :=
      mul_nonneg (Real.sqrt_nonneg n) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact le_of_pow_le_pow_left₀ two_ne_zero hsum_nn hsq
  exact (norm_sub_le _ _).trans (add_le_add htilde_norm le_rfl)

/-- Expected L1 norm bound on $\mathbf{g}_{r,t}$ given any surrogate discrepancy variance bound $V$:
$\mathbb{E}_{\mathbf{M}}[\|\mathbf{g}_{r,t}\|_2] \le
\sqrt{n/m}(\sqrt{\theta V} + \theta \|\mathbf{u}_t - \mathbf{y}\|_2)$. -/
theorem integral_norm_aggSurrogateGrad_le_of_var {n S m p d : ℕ} (ξ : I)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (y : EuclideanSpace ℝ (Fin n)) (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m)
    {V : ℝ} (hV : ∫ M, filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ^ 2
        ∂(stepMaskMeasure S m ξ) ≤ V) :
    ∫ M, ‖aggSurrogateGrad M a X y W r‖ ∂(stepMaskMeasure S m ξ) ≤
      Real.sqrt ((n : ℝ) / m) *
        (Real.sqrt (activeProb (ξ : ℝ) S * V) +
          activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W - y‖) := by
  set μ := stepMaskMeasure S m ξ
  have ⟨hm_tp, hm_g⟩ := aesm_tildePredVec_sub (S := S) (ξ : ℝ) a X y W r
  have hae_pt : ∀ᵐ M ∂μ, ‖aggSurrogateGrad M a X y W r‖ ≤
      Real.sqrt ((n : ℝ) / m) *
        (filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ +
          filterActiveInd M r * ‖predVec (ξ : ℝ) a X W - y‖) := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    exact (norm_aggSurrogateGrad_le_of_isBinaryMask hM (ξ : ℝ) ha hX y W r).trans_eq (by ring)
  let Btp : ℝ := Real.sqrt n * (∑ i : Fin n, ∑ r' : Fin m, ∑ j' : Fin p,
      |a r' j'| * |relu ⟪X i j', W r'⟫|) + ‖predVec (ξ : ℝ) a X W‖
  have htp_b : ∀ᵐ M ∂μ, ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ≤ Btp :=
    ae_norm_tildePredVec_sub_le ξ a X W r
  have hint_g : Integrable (fun M : Fin S → Fin m → ℝ ↦ ‖aggSurrogateGrad M a X y W r‖) μ := by
    refine Integrable.of_bound hm_g.aestronglyMeasurable
      (Real.sqrt ((n : ℝ) / m) * (Btp + ‖predVec (ξ : ℝ) a X W - y‖)) ?_
    filter_upwards [hae_pt, htp_b, ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM_bd hM_tp hM
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine hM_bd.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have hfi : filterActiveInd M r ≤ 1 := filterActiveInd_le_one M r
    have hfi0 : 0 ≤ filterActiveInd M r := filterActiveInd_nonneg_of_isBinaryMask hM r
    calc
      filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ +
          filterActiveInd M r * ‖predVec (ξ : ℝ) a X W - y‖
        ≤ 1 * Btp + 1 * ‖predVec (ξ : ℝ) a X W - y‖ := by gcongr
      _ = Btp + ‖predVec (ξ : ℝ) a X W - y‖ := by ring
  have hint_ind : Integrable (fun M : Fin S → Fin m → ℝ ↦ filterActiveInd M r) μ :=
    integrable_filterActiveInd ξ r
  have hint_ind_tp : Integrable (fun M : Fin S → Fin m → ℝ ↦
      filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖) μ := by
    refine Integrable.of_bound
      ((measurable_filterActiveInd r).mul hm_tp).aestronglyMeasurable Btp ?_
    filter_upwards [htp_b, ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM_tp hM
    rw [Real.norm_of_nonneg (mul_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)
      (norm_nonneg _))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (filterActiveInd_le_one M r)).trans hM_tp
  have hint_ind_tp2 : Integrable (fun M : Fin S → Fin m → ℝ ↦
      (filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖) ^ 2) μ := by
    refine Integrable.of_bound
      (((measurable_filterActiveInd r).mul hm_tp).pow_const 2).aestronglyMeasurable (Btp ^ 2) ?_
    filter_upwards [htp_b, ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM_tp hM
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have hfi : (filterActiveInd M r) ^ 2 ≤ 1 := by
      rcases filterActiveInd_eq_zero_or_one hM r with h0 | h1
      · simp [h0]
      · simp [h1]
    exact (mul_le_of_le_one_left (sq_nonneg _) hfi).trans (pow_le_pow_left₀ (norm_nonneg _) hM_tp 2)
  have hint_ind2 : Integrable (fun M : Fin S → Fin m → ℝ ↦ (filterActiveInd M r) ^ 2) μ := by
    refine Integrable.of_bound
      ((measurable_filterActiveInd r).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases filterActiveInd_eq_zero_or_one hM r with h0 | h1
    · simp [h0]
    · simp [h1]
  have hae_gh : (fun M : Fin S → Fin m → ℝ ↦ filterActiveInd M r *
        (filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖)) =ᵐ[μ]
      fun M ↦ filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rcases filterActiveInd_eq_zero_or_one hM r with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcs := sq_integral_mul_le_integral_mul_sq
    (g := fun M ↦ filterActiveInd M r)
    (h := fun M ↦ filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖)
    hint_ind2 (hint_ind_tp.congr hae_gh.symm) hint_ind_tp2
  have hae_ind2 : (fun M : Fin S → Fin m → ℝ ↦ (filterActiveInd M r) ^ 2) =ᵐ[μ]
      fun M ↦ filterActiveInd M r := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rcases filterActiveInd_eq_zero_or_one hM r with h0 | h1
    · simp [h0]
    · simp [h1]
  have hae_tp2 : (fun M : Fin S → Fin m → ℝ ↦
        (filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖) ^ 2) =ᵐ[μ]
      fun M ↦ filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ^ 2 := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rcases filterActiveInd_eq_zero_or_one hM r with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [integral_congr_ae hae_gh, integral_congr_ae hae_ind2, integral_congr_ae hae_tp2,
    integral_filterActiveInd] at hcs
  have hcs_le : (∫ M, filterActiveInd M r *
        ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ∂μ) ^ 2 ≤
      activeProb (ξ : ℝ) S * V :=
    hcs.trans (mul_le_mul_of_nonneg_left hV (activeProb_nonneg ξ.2.1 ξ.2.2 S))
  have hsqrt_le : ∫ M, filterActiveInd M r *
        ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ∂μ ≤
      Real.sqrt (activeProb (ξ : ℝ) S * V) := by
    have h0 : 0 ≤ activeProb (ξ : ℝ) S * V := (sq_nonneg _).trans hcs_le
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
      (hcs_le.trans_eq (Real.sq_sqrt h0).symm)
  calc
    ∫ M, ‖aggSurrogateGrad M a X y W r‖ ∂μ
      ≤ ∫ M, Real.sqrt ((n : ℝ) / m) *
          (filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ +
            filterActiveInd M r * ‖predVec (ξ : ℝ) a X W - y‖) ∂μ :=
          integral_mono_ae hint_g
            ((hint_ind_tp.add (hint_ind.mul_const _)).const_mul _) hae_pt
    _ = Real.sqrt ((n : ℝ) / m) *
          ((∫ M, filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ∂μ) +
            (∫ M, filterActiveInd M r ∂μ) * ‖predVec (ξ : ℝ) a X W - y‖) := by
          rw [integral_const_mul, integral_add hint_ind_tp (hint_ind.mul_const _),
            integral_mul_const]
    _ ≤ Real.sqrt ((n : ℝ) / m) *
          (Real.sqrt (activeProb (ξ : ℝ) S * V) +
            activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W - y‖) := by
          rw [integral_filterActiveInd]; gcongr

/-- Expected L1 norm bound on $\mathbf{g}_{r,t}$ specialized to `surrogatePredVarBound`. -/
theorem integral_norm_aggSurrogateGrad_le {n S m p d : ℕ} (ξ : I)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (y : EuclideanSpace ℝ (Fin n)) {W₀ W : Fin m → EuclideanSpace ℝ (Fin d)}
    {κ R Brow : ℝ} (hBrow : 0 ≤ Brow) (hW : ∀ r : Fin m, ‖W r - W₀ r‖ ≤ R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hrow : ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow) (r : Fin m) :
    ∫ M, ‖aggSurrogateGrad M a X y W r‖ ∂(stepMaskMeasure S m ξ) ≤
      Real.sqrt ((n : ℝ) / m) *
        (Real.sqrt (activeProb (ξ : ℝ) S * surrogatePredVarBound m n S (ξ : ℝ) κ R Brow) +
          activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W - y‖) :=
  integral_norm_aggSurrogateGrad_le_of_var ξ ha hX y W r
    (integral_filterActiveInd_mul_norm_sq_tildePredVec_sub_predVec_le
      ξ ha hX hBrow hW hinner hrow r)

/-- Expected squared Euclidean norm bound on $\mathbf{g}_{r,t}$ given any surrogate discrepancy
variance bound $V$:
$\mathbb{E}_{\mathbf{M}}[\|\mathbf{g}_{r,t}\|_2^2] \le
\frac{2n}{m}(V + \theta \|\mathbf{u}_t - \mathbf{y}\|_2^2)$. -/
theorem integral_norm_sq_aggSurrogateGrad_le_of_var {n S m p d : ℕ} (ξ : I)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (y : EuclideanSpace ℝ (Fin n)) (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m)
    {V : ℝ} (hV : ∫ M, filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ^ 2
        ∂(stepMaskMeasure S m ξ) ≤ V) :
    ∫ M, ‖aggSurrogateGrad M a X y W r‖ ^ 2 ∂(stepMaskMeasure S m ξ) ≤
      2 * ((n : ℝ) / m) * (V + activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W - y‖ ^ 2) := by
  set μ := stepMaskMeasure S m ξ
  have ⟨hm_tp, hm_g⟩ := aesm_tildePredVec_sub (S := S) (ξ : ℝ) a X y W r
  have hae_pt : ∀ᵐ M ∂μ, ‖aggSurrogateGrad M a X y W r‖ ^ 2 ≤
      2 * ((n : ℝ) / m) *
        (filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ^ 2 +
          filterActiveInd M r * ‖predVec (ξ : ℝ) a X W - y‖ ^ 2) := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    exact norm_sq_aggSurrogateGrad_le_of_isBinaryMask hM (ξ : ℝ) ha hX y W r
  let Btp : ℝ := Real.sqrt n * (∑ i : Fin n, ∑ r' : Fin m, ∑ j' : Fin p,
      |a r' j'| * |relu ⟪X i j', W r'⟫|) + ‖predVec (ξ : ℝ) a X W‖
  have htp_b : ∀ᵐ M ∂μ, ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ≤ Btp :=
    ae_norm_tildePredVec_sub_le ξ a X W r
  have hint_g2 : Integrable (fun M : Fin S → Fin m → ℝ ↦ ‖aggSurrogateGrad M a X y W r‖ ^ 2) μ := by
    refine Integrable.of_bound (hm_g.pow_const 2).aestronglyMeasurable
      (2 * ((n : ℝ) / m) * (Btp ^ 2 + ‖predVec (ξ : ℝ) a X W - y‖ ^ 2)) ?_
    filter_upwards [hae_pt, htp_b, ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM_bd hM_tp hM
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine hM_bd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hfi : filterActiveInd M r ≤ 1 := filterActiveInd_le_one M r
    have hfi0 : 0 ≤ filterActiveInd M r := filterActiveInd_nonneg_of_isBinaryMask hM r
    have htp2 : ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ^ 2 ≤ Btp ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hM_tp 2
    calc
      filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ^ 2 +
          filterActiveInd M r * ‖predVec (ξ : ℝ) a X W - y‖ ^ 2
        ≤ 1 * Btp ^ 2 + 1 * ‖predVec (ξ : ℝ) a X W - y‖ ^ 2 := by gcongr
      _ = Btp ^ 2 + ‖predVec (ξ : ℝ) a X W - y‖ ^ 2 := by ring
  have hint_ind : Integrable (fun M : Fin S → Fin m → ℝ ↦ filterActiveInd M r) μ :=
    integrable_filterActiveInd ξ r
  have hint_ind_tp2 : Integrable (fun M : Fin S → Fin m → ℝ ↦
      filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ^ 2) μ := by
    refine Integrable.of_bound
      ((measurable_filterActiveInd r).mul (hm_tp.pow_const 2)).aestronglyMeasurable (Btp ^ 2) ?_
    filter_upwards [htp_b, ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM_tp hM
    rw [Real.norm_of_nonneg
      (mul_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r) (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (filterActiveInd_le_one M r)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hM_tp 2)
  calc
    ∫ M, ‖aggSurrogateGrad M a X y W r‖ ^ 2 ∂μ
      ≤ ∫ M, 2 * ((n : ℝ) / m) *
          (filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ^ 2 +
            filterActiveInd M r * ‖predVec (ξ : ℝ) a X W - y‖ ^ 2) ∂μ :=
          integral_mono_ae hint_g2 ((hint_ind_tp2.add (hint_ind.mul_const _)).const_mul _) hae_pt
    _ = 2 * ((n : ℝ) / m) *
          ((∫ M, filterActiveInd M r * ‖tildePredVec M a X W r - predVec (ξ : ℝ) a X W‖ ^ 2 ∂μ) +
            (∫ M, filterActiveInd M r ∂μ) * ‖predVec (ξ : ℝ) a X W - y‖ ^ 2) := by
          rw [integral_const_mul, integral_add hint_ind_tp2 (hint_ind.mul_const _),
            integral_mul_const]
    _ ≤ 2 * ((n : ℝ) / m) * (V + activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W - y‖ ^ 2) := by
          rw [integral_filterActiveInd]; gcongr

/-- Expected squared Euclidean norm bound on $\mathbf{g}_{r,t}$ specialized to
`surrogatePredVarBound`. -/
theorem integral_norm_sq_aggSurrogateGrad_le {n S m p d : ℕ} (ξ : I)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (y : EuclideanSpace ℝ (Fin n)) {W₀ W : Fin m → EuclideanSpace ℝ (Fin d)}
    {κ R Brow : ℝ} (hBrow : 0 ≤ Brow) (hW : ∀ r : Fin m, ‖W r - W₀ r‖ ≤ R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hrow : ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ Brow) (r : Fin m) :
    ∫ M, ‖aggSurrogateGrad M a X y W r‖ ^ 2 ∂(stepMaskMeasure S m ξ) ≤
      2 * ((n : ℝ) / m) *
        (surrogatePredVarBound m n S (ξ : ℝ) κ R Brow +
          activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W - y‖ ^ 2) :=
  integral_norm_sq_aggSurrogateGrad_le_of_var ξ ha hX y W r
    (integral_filterActiveInd_mul_norm_sq_tildePredVec_sub_predVec_le
      ξ ha hX hBrow hW hinner hrow r)

end

end Papers.arxiv_2210_16105
