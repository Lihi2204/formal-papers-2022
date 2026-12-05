module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Ponce, Ruipeng Li, Christina Mao,
   Panayot Vassilevski, "Multilevel-in-Layer Training for Deep Neural Network Regression",
   arXiv:2211.06515 (v1), https://arxiv.org/abs/2211.06515. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.Lipschitz
public import PaperLib.NumericalAnalysis.LinearAlgebra.Aggregation
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2211_06515.Defs
import Mathlib.Logic.Equiv.Prod

/-!
# DNN Objective Calculus and Multilevel Transfer Operators

Feedforward deep neural network objective identities, $C^n$ regularity of forward passes and
training objectives, fine-to-coarse nonlinear RAP restriction and coarse-to-fine prolongation
derivations, inner-product adjointness $R = P^T$, and parameter-space projection properties
$\Pi P = I$ and $Q^2 = Q$, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.06515».dnnMSEObj_eq_dnnObj`,
  `Papers.«arxiv-2211.06515».dnnBatchObj_id`,
  `Papers.«arxiv-2211.06515».avg_all_minibatches_dnnBatchObj`: reduction of the mean-squared error
  objective to `dnnObj` and exact empirical-risk identities for full-dataset, singleton, and
  uniformly averaged minibatch functionals.
- `Papers.«arxiv-2211.06515».contDiff_evalDNN`,
  `Papers.«arxiv-2211.06515».contDiff_dnnObj`,
  `Papers.«arxiv-2211.06515».hasGradientAt_dnnObj`,
  `Papers.«arxiv-2211.06515».hasFDerivAt_gradient_dnnObj`: $C^n$ smoothness of the unrolled DNN
  evaluation map and training objectives, certifying non-junk `gradient` and
  `TauCeti.hessianOperator` derivatives on `DNNParams d`.
- `Papers.«arxiv-2211.06515».rapLayerState`,
  `Papers.«arxiv-2211.06515».pi_mulVec_dnnLayerState_eq_rapLayerState`,
  `Papers.«arxiv-2211.06515».rapLayerState_eq_dnnLayerState_fineToCoarseMap`,
  `Papers.«arxiv-2211.06515».norm_pi_mulVec_dnnLayerState_sub_le`: coarse nonlinear RAP layer
  recurrence, exact restriction identities under subspace invariance and $\pi$-commutation, and
  quantitative Lipschitz error propagation.
- `Papers.«arxiv-2211.06515».dnnLayerState_prolongationMap`,
  `Papers.«arxiv-2211.06515».evalDNN_prolongationMap`,
  `Papers.«arxiv-2211.06515».dnnObj_eq_galerkinCoarseObj_of_uncoarsened_io`: exact coarse-to-fine
  prolongation recurrence and Galerkin objective identity under layerwise projection and
  $P$-commutation (including piecewise-constant aggregation partitions for arbitrary $\varphi$).
- `Papers.«arxiv-2211.06515».inner_bias_prolongationMap`,
  `Papers.«arxiv-2211.06515».inner_weight_prolongationMap`,
  `Papers.«arxiv-2211.06515».restrictionMap_eq_adjoint_prolongationMap`: coordinate-sum proof that
  the parameter restriction operator $R$ equals the Hilbert-space adjoint $P^T$, paired with
  `exists_paperRawRestrictionMap_ne_adjoint` witnessing the bias-index discrepancy in raw
  Equation (16).
- `Papers.«arxiv-2211.06515».fineToCoarseMap_comp_prolongationMap`,
  `Papers.«arxiv-2211.06515».isIdempotentElem_coarseProjector_dnn`,
  `Papers.«arxiv-2211.06515».exists_twoLayer_transfer_witness`: parameter-space projection
  identities $\Pi P = I$ and $Q^2 = Q$, together with a concrete $2 \to 4 \to 1$ to
  $2 \to 2 \to 1$ multi-layer witness satisfying all transfer and Galerkin properties.

## Source correspondence

- `arXiv:2211.06515v1`, Section 4 (`fas.tex`, lines 248–270, Equations `eq:nn_obj`,
  `mean squared  loss functional`, `batch functional`).
- `arXiv:2211.06515v1`, Section 5.1 (`fas.tex`, lines 322–380, Equations
  `DNN recurrence in subspace`, `coarse nonlinear RAP DNN recurrence`,
  `activation function approx with pi`, `coarse DNN parameters`, `restricted DNN recurrence`,
  `fine-to-coarse transfer mapping`).
- `arXiv:2211.06515v1`, Section 5.2 (`fas.tex`, lines 383–405, Equations
  `activation function approx with P`, `interpolation mapping`).
- `arXiv:2211.06515v1`, Section 5.3 (`fas.tex`, lines 407–476, Equation `restriction mapping`,
  Lemma `lemma: R = transpose of P`, Lemma `projection property of pi p`).
-/

public section

namespace Papers.arxiv_2211_06515

open scoped InnerProductSpace Matrix NNReal

/-! ### 1. Feedforward DNN Objective Identities and Smoothness (Section 4) -/

section DNNObjectivesAndSmoothness

/-- The mean-squared error DNN functional is an instance of `dnnObj` with scaled squared
Euclidean residual loss on each sample. -/
theorem dnnMSEObj_eq_dnnObj {n_L N : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (y_out : Fin N → EuclideanSpace ℝ (Fin d.outDim))
    (x : DNNParams d) :
    dnnMSEObj φ y_in y_out x =
      dnnObj φ y_in (fun s pred ↦ (N : ℝ)⁻¹ * ‖y_out s - WithLp.toLp 2 pred‖ ^ 2) x := by
  rw [dnnMSEObj_apply, dnnObj_apply, Finset.mul_sum]

/-- When `N ≠ 0`, multiplying `dnnMSEObj` by `N` recovers the unscaled sum-of-squares `dnnObj`
functional. -/
theorem mul_dnnMSEObj_eq_dnnObj {n_L N : ℕ} {d : LayerDims n_L} (hN : N ≠ 0) (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (y_out : Fin N → EuclideanSpace ℝ (Fin d.outDim))
    (x : DNNParams d) :
    (N : ℝ) * dnnMSEObj φ y_in y_out x =
      dnnObj φ y_in (fun s pred ↦ ‖y_out s - WithLp.toLp 2 pred‖ ^ 2) x := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [dnnMSEObj_apply, dnnObj_apply, ← mul_assoc, mul_inv_cancel₀ hN', one_mul]

/-- Any minibatch indexing that bijects onto `Fin N` evaluates to `(N : ℝ)⁻¹` times the full
dataset objective `dnnObj`. -/
theorem dnnBatchObj_bijective {n_L N : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ)
    {batch : Fin N → Fin N} (hbatch : Function.Bijective batch) (x : DNNParams d) :
    dnnBatchObj φ y_in L batch x = (N : ℝ)⁻¹ * dnnObj φ y_in L x := by
  rw [dnnBatchObj_apply, dnnObj_apply]
  congr 1
  exact Fintype.sum_bijective batch hbatch _ _ fun _ ↦ rfl

/-- Evaluating `dnnBatchObj` on the identity minibatch `id : Fin N → Fin N` yields `(N : ℝ)⁻¹`
times `dnnObj`. -/
theorem dnnBatchObj_id {n_L N : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ)
    (x : DNNParams d) :
    dnnBatchObj φ y_in L (id : Fin N → Fin N) x = (N : ℝ)⁻¹ * dnnObj φ y_in L x :=
  dnnBatchObj_bijective φ y_in L Function.bijective_id x

/-- Summing singleton-minibatch objectives over all `N` samples recovers `dnnObj`, so their
empirical mean equals `(N : ℝ)⁻¹ * dnnObj`. -/
theorem sum_singleton_dnnBatchObj {n_L N : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ)
    (x : DNNParams d) :
    (∑ s : Fin N, dnnBatchObj φ y_in L (fun _ : Fin 1 ↦ s) x) = dnnObj φ y_in L x := by
  rw [dnnObj_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [dnnBatchObj_apply]
  simp

/-- Averaging singleton-minibatch objectives uniformly over `Fin N` yields `(N : ℝ)⁻¹ * dnnObj`. -/
theorem avg_singleton_dnnBatchObj {n_L N : ℕ} {d : LayerDims n_L} (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ)
    (x : DNNParams d) :
    (N : ℝ)⁻¹ * (∑ s : Fin N, dnnBatchObj φ y_in L (fun _ : Fin 1 ↦ s) x) =
      (N : ℝ)⁻¹ * dnnObj φ y_in L x := by
  rw [sum_singleton_dnnBatchObj]

/-- Uniformly averaging `dnnBatchObj` over all `N ^ m` minibatches `batch : Fin m → Fin N`
with `m ≠ 0` and `N ≠ 0` yields the exact empirical risk `(N : ℝ)⁻¹ * dnnObj`. -/
theorem avg_all_minibatches_dnnBatchObj {n_L N m : ℕ} {d : LayerDims n_L}
    (hm : m ≠ 0) (hN : N ≠ 0) (φ : ℝ → ℝ)
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ)
    (x : DNNParams d) :
    ((N : ℝ) ^ m)⁻¹ * (∑ batch : Fin m → Fin N, dnnBatchObj φ y_in L batch x) =
      (N : ℝ)⁻¹ * dnnObj φ y_in L x := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hNm : (N : ℝ) ^ m ≠ 0 := pow_ne_zero m hN'
  let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hcard_compl : ∀ j : Fin m,
      (Fintype.card ({i : Fin m // i ≠ j} → Fin N) : ℝ) * (N : ℝ) = (N : ℝ) ^ m := by
    intro j
    have heq := Fintype.card_congr (Equiv.piSplitAt j fun _ : Fin m ↦ Fin N)
    have hcard_lhs : Fintype.card (Fin m → Fin N) = N ^ m := by simp
    rw [hcard_lhs, Fintype.card_prod, Fintype.card_fin] at heq
    have heq' : (N : ℝ) * (Fintype.card ({i : Fin m // i ≠ j} → Fin N) : ℝ) = (N : ℝ) ^ m := by
      exact_mod_cast heq.symm
    linarith
  have hslot : ∀ j : Fin m,
      (∑ batch : Fin m → Fin N, L (batch j) (evalDNN φ x (y_in (batch j)))) =
        (Fintype.card ({i : Fin m // i ≠ j₀} → Fin N) : ℝ) * dnnObj φ y_in L x := by
    intro j
    let g : Fin N × ({i : Fin m // i ≠ j} → Fin N) → ℝ :=
      fun p ↦ L p.1 (evalDNN φ x (y_in p.1))
    change (∑ batch : Fin m → Fin N, g (Equiv.piSplitAt j (fun _ ↦ Fin N) batch)) = _
    rw [Equiv.sum_comp (Equiv.piSplitAt j fun _ : Fin m ↦ Fin N) g, Fintype.sum_prod_type]
    simp only [g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, dnnObj_apply]
    congr 1
    apply mul_right_cancel₀ hN'
    rw [hcard_compl j, hcard_compl j₀]
  have hsum :
      (∑ batch : Fin m → Fin N, dnnBatchObj φ y_in L batch x) =
        (Fintype.card ({i : Fin m // i ≠ j₀} → Fin N) : ℝ) * dnnObj φ y_in L x := by
    simp only [dnnBatchObj_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hm', one_mul]
  rw [hsum]
  apply mul_right_cancel₀ hN'
  calc
    ((N : ℝ) ^ m)⁻¹ *
        ((Fintype.card ({i : Fin m // i ≠ j₀} → Fin N) : ℝ) * dnnObj φ y_in L x) * (N : ℝ)
      = ((N : ℝ) ^ m)⁻¹ *
          (((Fintype.card ({i : Fin m // i ≠ j₀} → Fin N) : ℝ) * (N : ℝ)) *
            dnnObj φ y_in L x) := by ring
    _ = ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m * dnnObj φ y_in L x) := by rw [hcard_compl j₀]
    _ = dnnObj φ y_in L x := by rw [← mul_assoc, inv_mul_cancel₀ hNm, one_mul]
    _ = (N : ℝ)⁻¹ * dnnObj φ y_in L x * (N : ℝ) := by
          rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hN', one_mul]

private noncomputable def weightEntryCLM {n_L : ℕ} {d : LayerDims n_L}
    (k : Fin (n_L + 1)) (r : Fin (d.layerOut k)) (s : Fin (d.layerIn k)) :
    DNNParams d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ weightAt x k r s
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }

private noncomputable def biasEntryCLM {n_L : ℕ} {d : LayerDims n_L}
    (k : Fin (n_L + 1)) (i : Fin (d.layerOut k)) :
    DNNParams d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ biasAt x k i
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }

/-- Joint $C^n$ regularity of every layer state `dnnLayerState φ x y_in k` with respect to both
unrolled parameters `x` and network input `y_in` whenever the scalar activation `φ` is $C^n$. -/
theorem contDiff_dnnLayerState_uncurried {n_L : ℕ} {d : LayerDims n_L} {n : WithTop ℕ∞}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ n φ) (k : Fin (n_L + 2)) :
    ContDiff ℝ n (fun p : DNNParams d × (Fin d.inDim → ℝ) ↦ dnnLayerState φ p.1 p.2 k) := by
  induction k using Fin.induction with
  | zero =>
      simpa only [dnnLayerState_zero] using contDiff_snd
  | succ j ih =>
      rw [contDiff_pi]
      intro r
      have hfun : (fun p : DNNParams d × (Fin d.inDim → ℝ) ↦ dnnLayerState φ p.1 p.2 j.succ r) =
          fun p ↦ φ ((∑ s : Fin (d.layerIn j),
            weightAt p.1 j r s * dnnLayerState φ p.1 p.2 j.castSucc s) + biasAt p.1 j r) := by
        ext p
        simp [dnnLayerState_succ, NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct]
      rw [hfun]
      refine hφ.comp (ContDiff.add ?_ ((biasEntryCLM j r).contDiff.comp contDiff_fst))
      refine ContDiff.sum fun s _ ↦ ?_
      exact ((weightEntryCLM j r s).contDiff.comp contDiff_fst).mul
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (d.layerIn j))
          (φ := fun _ ↦ ℝ) s).contDiff.comp ih)

/-- Parameter-space $C^n$ regularity of `dnnLayerState φ · y_in k` for any $C^n$ activation `φ`. -/
theorem contDiff_dnnLayerState {n_L : ℕ} {d : LayerDims n_L} {n : WithTop ℕ∞}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ n φ) (y_in : Fin d.inDim → ℝ) (k : Fin (n_L + 2)) :
    ContDiff ℝ n (fun x : DNNParams d ↦ dnnLayerState φ x y_in k) :=
  (contDiff_dnnLayerState_uncurried hφ k).comp (contDiff_id.prodMk contDiff_const)

/-- Parameter-space $C^n$ regularity of the DNN forward evaluation map `fun x ↦ evalDNN φ x y_in`
for any $C^n$ activation `φ`. -/
theorem contDiff_evalDNN {n_L : ℕ} {d : LayerDims n_L} {n : WithTop ℕ∞}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ n φ) (y_in : Fin d.inDim → ℝ) :
    ContDiff ℝ n (fun x : DNNParams d ↦ evalDNN φ x y_in) := by
  simpa only [evalDNN_apply] using contDiff_dnnLayerState hφ y_in (Fin.last (n_L + 1))

/-- $C^n$ regularity of the full-dataset training objective `dnnObj φ y_in L` whenever `φ` and
each sample loss `L s` are $C^n$. -/
theorem contDiff_dnnObj {n_L N : ℕ} {d : LayerDims n_L} {n : WithTop ℕ∞}
    {φ : ℝ → ℝ} {L : Fin N → (Fin d.outDim → ℝ) → ℝ}
    (hφ : ContDiff ℝ n φ) (hL : ∀ s : Fin N, ContDiff ℝ n (L s))
    (y_in : Fin N → Fin d.inDim → ℝ) :
    ContDiff ℝ n (dnnObj φ y_in L) := by
  rw [dnnObj_def]
  exact ContDiff.sum fun s _ ↦ (hL s).comp (contDiff_evalDNN hφ (y_in s))

/-- $C^n$ regularity of the mean-squared error training objective `dnnMSEObj φ y_in y_out`
whenever the scalar activation `φ` is $C^n$. -/
theorem contDiff_dnnMSEObj {n_L N : ℕ} {d : LayerDims n_L} {n : WithTop ℕ∞}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ n φ)
    (y_in : Fin N → Fin d.inDim → ℝ) (y_out : Fin N → EuclideanSpace ℝ (Fin d.outDim)) :
    ContDiff ℝ n (dnnMSEObj φ y_in y_out) := by
  have hloss : ∀ s : Fin N,
      ContDiff ℝ n (fun pred : Fin d.outDim → ℝ ↦
        (N : ℝ)⁻¹ * ‖y_out s - WithLp.toLp 2 pred‖ ^ 2) := by
    intro s
    have hsq : (fun pred : Fin d.outDim → ℝ ↦
        (N : ℝ)⁻¹ * ‖y_out s - WithLp.toLp 2 pred‖ ^ 2) =
          fun pred ↦ (N : ℝ)⁻¹ * ∑ i : Fin d.outDim, (WithLp.ofLp (y_out s) i - pred i) ^ 2 := by
      ext pred
      congr 1
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      rfl
    rw [hsq]
    refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
    have hdiff :
        ContDiff ℝ n (fun pred : Fin d.outDim → ℝ ↦ WithLp.ofLp (y_out s) i - pred i) :=
      contDiff_const.sub
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d.outDim) (φ := fun _ ↦ ℝ) i).contDiff
    simpa only [sq] using hdiff.mul hdiff
  have heq : dnnMSEObj φ y_in y_out =
      dnnObj φ y_in (fun s pred ↦ (N : ℝ)⁻¹ * ‖y_out s - WithLp.toLp 2 pred‖ ^ 2) :=
    funext (dnnMSEObj_eq_dnnObj φ y_in y_out)
  rw [heq]
  exact contDiff_dnnObj hφ hloss y_in

/-- $C^n$ regularity of the minibatch objective `dnnBatchObj φ y_in L batch` whenever `φ` and
each sample loss `L s` are $C^n$. -/
theorem contDiff_dnnBatchObj {n_L N m : ℕ} {d : LayerDims n_L} {n : WithTop ℕ∞}
    {φ : ℝ → ℝ} {L : Fin N → (Fin d.outDim → ℝ) → ℝ}
    (hφ : ContDiff ℝ n φ) (hL : ∀ s : Fin N, ContDiff ℝ n (L s))
    (y_in : Fin N → Fin d.inDim → ℝ) (batch : Fin m → Fin N) :
    ContDiff ℝ n (dnnBatchObj φ y_in L batch) := by
  rw [dnnBatchObj_def]
  exact contDiff_const.mul
    (ContDiff.sum fun j _ ↦ (hL (batch j)).comp (contDiff_evalDNN hφ (y_in (batch j))))

/-- For $C^1$ activation `φ` and $C^1$ sample losses `L s`, `dnnObj φ y_in L` is Fréchet
differentiable everywhere and `gradient (dnnObj φ y_in L) x` is its genuine Hilbert-space Riesz
gradient at every parameter vector `x : DNNParams d`. -/
theorem hasGradientAt_dnnObj {n_L N : ℕ} {d : LayerDims n_L}
    {φ : ℝ → ℝ} {L : Fin N → (Fin d.outDim → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hL : ∀ s : Fin N, ContDiff ℝ 1 (L s))
    (y_in : Fin N → Fin d.inDim → ℝ) (x : DNNParams d) :
    HasGradientAt (dnnObj φ y_in L) (gradient (dnnObj φ y_in L) x) x :=
  ((contDiff_dnnObj hφ hL y_in).differentiable one_ne_zero x).hasGradientAt

/-- For $C^2$ activation `φ` and $C^2$ sample losses `L s`, `TauCeti.hessianOperator` of
`dnnObj φ y_in L` is the genuine Fréchet derivative of `gradient (dnnObj φ y_in L)` and is
self-adjoint at every `x : DNNParams d`. -/
theorem hasFDerivAt_gradient_dnnObj {n_L N : ℕ} {d : LayerDims n_L}
    {φ : ℝ → ℝ} {L : Fin N → (Fin d.outDim → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hL : ∀ s : Fin N, ContDiff ℝ 2 (L s))
    (y_in : Fin N → Fin d.inDim → ℝ) (x : DNNParams d) :
    HasFDerivAt (gradient (dnnObj φ y_in L))
      (TauCeti.hessianOperator (dnnObj φ y_in L) x) x ∧
      IsSelfAdjoint (TauCeti.hessianOperator (dnnObj φ y_in L) x) := by
  have hc2 : ContDiffAt ℝ 2 (dnnObj φ y_in L) x :=
    (contDiff_dnnObj hφ hL y_in).contDiffAt
  exact ⟨hc2.hasFDerivAt_gradient, hc2.isSelfAdjoint_hessianOperator⟩

end DNNObjectivesAndSmoothness

/-! ### 2. Fine-to-Coarse DNN Restriction Derivation (Section 5.1) -/

section FineToCoarseRestriction

/-- Coarse nonlinear RAP layer recurrence $y_0^c = y^{\mathrm{in}}_c$,
$y_{k+1}^c = \pi_{k+1} \varphi(W_k P_k y_k^c + b_k)$ induced on coarse layer spaces by fine
parameters `x` and layer transfer matrices `T`. -/
def rapLayerState {n_L : ℕ} {d d_c : LayerDims n_L} (T : LayerTransferOps d d_c)
    (φ : ℝ → ℝ) (x : DNNParams d) (y_in_c : Fin d_c.inDim → ℝ) :
    (k : Fin (n_L + 2)) → (Fin (d_c.width k) → ℝ) :=
  Fin.induction y_in_c fun k y_k_c ↦
    T.π k.succ *ᵥ
      NeuralNetwork.multidimAct φ (weightAt x k *ᵥ (T.P k.castSucc *ᵥ y_k_c) + biasAt x k)

@[simp, grind =]
theorem rapLayerState_zero {n_L : ℕ} {d d_c : LayerDims n_L} (T : LayerTransferOps d d_c)
    (φ : ℝ → ℝ) (x : DNNParams d) (y_in_c : Fin d_c.inDim → ℝ) :
    rapLayerState T φ x y_in_c 0 = y_in_c :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem rapLayerState_succ {n_L : ℕ} {d d_c : LayerDims n_L} (T : LayerTransferOps d d_c)
    (φ : ℝ → ℝ) (x : DNNParams d) (y_in_c : Fin d_c.inDim → ℝ) (k : Fin (n_L + 1)) :
    rapLayerState T φ x y_in_c k.succ =
      T.π k.succ *ᵥ
        NeuralNetwork.multidimAct φ
          (weightAt x k *ᵥ (T.P k.castSucc *ᵥ rapLayerState T φ x y_in_c k.castSucc) +
            biasAt x k) :=
  Fin.induction_succ _ _ k

/-- Output evaluation $y_{n_L + 1}^c$ of the coarse nonlinear RAP recurrence. -/
def rapEvalDNN {n_L : ℕ} {d d_c : LayerDims n_L} (T : LayerTransferOps d d_c)
    (φ : ℝ → ℝ) (x : DNNParams d) (y_in_c : Fin d_c.inDim → ℝ) : Fin d_c.outDim → ℝ :=
  rapLayerState T φ x y_in_c (Fin.last (n_L + 1))

theorem rapEvalDNN_def {n_L : ℕ} {d d_c : LayerDims n_L} (T : LayerTransferOps d d_c)
    (φ : ℝ → ℝ) (x : DNNParams d) :
    rapEvalDNN T φ x = fun y_in_c ↦ rapLayerState T φ x y_in_c (Fin.last (n_L + 1)) := by
  rfl

@[simp, grind =]
theorem rapEvalDNN_apply {n_L : ℕ} {d d_c : LayerDims n_L} (T : LayerTransferOps d d_c)
    (φ : ℝ → ℝ) (x : DNNParams d) (y_in_c : Fin d_c.inDim → ℝ) :
    rapEvalDNN T φ x y_in_c = rapLayerState T φ x y_in_c (Fin.last (n_L + 1)) := by
  rfl

/-- Subspace DNN recurrence: if layer state $y_k$ is fixed by the layer projector $P_k \pi_k$,
then $\pi_{k+1} y_{k+1} = \pi_{k+1} \varphi(W_k P_k \pi_k y_k + b_k)$. -/
theorem pi_mulVec_dnnLayerState_succ_of_subspace {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (φ : ℝ → ℝ) (x : DNNParams d) (y_in : Fin d.inDim → ℝ)
    (k : Fin (n_L + 1))
    (hsub : T.P k.castSucc *ᵥ (T.π k.castSucc *ᵥ dnnLayerState φ x y_in k.castSucc) =
      dnnLayerState φ x y_in k.castSucc) :
    T.π k.succ *ᵥ dnnLayerState φ x y_in k.succ =
      T.π k.succ *ᵥ
        NeuralNetwork.multidimAct φ
          (weightAt x k *ᵥ (T.P k.castSucc *ᵥ (T.π k.castSucc *ᵥ
            dnnLayerState φ x y_in k.castSucc)) + biasAt x k) := by
  rw [dnnLayerState_succ, hsub]

/-- When every non-output layer state satisfies exact subspace invariance $P_j \pi_j y_j = y_j$,
the restricted fine layer states $\pi_k y_k$ coincide identically with `rapLayerState`. -/
theorem pi_mulVec_dnnLayerState_eq_rapLayerState {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (φ : ℝ → ℝ) (x : DNNParams d) (y_in : Fin d.inDim → ℝ)
    (hsub : ∀ j : Fin (n_L + 1),
      T.P j.castSucc *ᵥ (T.π j.castSucc *ᵥ dnnLayerState φ x y_in j.castSucc) =
        dnnLayerState φ x y_in j.castSucc)
    (k : Fin (n_L + 2)) :
    T.π k *ᵥ dnnLayerState φ x y_in k = rapLayerState T φ x (T.π 0 *ᵥ y_in) k := by
  induction k using Fin.induction with
  | zero =>
      rw [dnnLayerState_zero, rapLayerState_zero]
  | succ j ih =>
      rw [pi_mulVec_dnnLayerState_succ_of_subspace T φ x y_in j (hsub j), rapLayerState_succ, ih]

/-- Under `T.HasLayerProjection`, if every non-output layer state lies in the range of
prolongation $P_j$, then $\pi_k y_k$ equals `rapLayerState T φ x (T.π 0 *ᵥ y_in) k` for all `k`. -/
theorem pi_mulVec_dnnLayerState_eq_rapLayerState_of_mem_range {n_L : ℕ} {d d_c : LayerDims n_L}
    {T : LayerTransferOps d d_c} (hproj : T.HasLayerProjection)
    (φ : ℝ → ℝ) (x : DNNParams d) (y_in : Fin d.inDim → ℝ)
    (hrange : ∀ j : Fin (n_L + 1),
      ∃ u_c : Fin (d_c.layerIn j) → ℝ,
        dnnLayerState φ x y_in j.castSucc = T.P j.castSucc *ᵥ u_c)
    (k : Fin (n_L + 2)) :
    T.π k *ᵥ dnnLayerState φ x y_in k = rapLayerState T φ x (T.π 0 *ᵥ y_in) k := by
  refine pi_mulVec_dnnLayerState_eq_rapLayerState T φ x y_in (fun j ↦ ?_) k
  rcases hrange j with ⟨u_c, hu⟩
  have h1 : T.π j.castSucc *ᵥ (T.P j.castSucc *ᵥ u_c) = u_c := by
    rw [Matrix.mulVec_mulVec, T.hasLayerProjection_iff.mp hproj j.castSucc, Matrix.one_mulVec]
  rw [hu, h1]

/-- When restriction matrices $\pi_{k+1}$ commute with componentwise activation $\varphi$, the
coarse nonlinear RAP recurrence coincides at every layer with the coarse DNN recurrence evaluated
at the restricted parameters `fineToCoarseMap T x`. -/
theorem rapLayerState_eq_dnnLayerState_fineToCoarseMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (φ : ℝ → ℝ) (x : DNNParams d)
    (hcomm : ∀ (k : Fin (n_L + 1)) (z : Fin (d.layerOut k) → ℝ),
      T.π k.succ *ᵥ NeuralNetwork.multidimAct φ z =
        NeuralNetwork.multidimAct φ (T.π k.succ *ᵥ z))
    (y_in_c : Fin d_c.inDim → ℝ) (k : Fin (n_L + 2)) :
    rapLayerState T φ x y_in_c k = dnnLayerState φ (fineToCoarseMap T x) y_in_c k := by
  induction k using Fin.induction with
  | zero =>
      rw [rapLayerState_zero, dnnLayerState_zero]
  | succ j ih =>
      rw [rapLayerState_succ, hcomm j, dnnLayerState_succ, ih, weightAt_fineToCoarseMap,
        biasAt_fineToCoarseMap, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]

/-- Under $\pi$-commutation with $\varphi$, `rapEvalDNN` coincides with
`evalDNN φ (fineToCoarseMap T x)`. -/
theorem rapEvalDNN_eq_evalDNN_fineToCoarseMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (φ : ℝ → ℝ) (x : DNNParams d)
    (hcomm : ∀ (k : Fin (n_L + 1)) (z : Fin (d.layerOut k) → ℝ),
      T.π k.succ *ᵥ NeuralNetwork.multidimAct φ z =
        NeuralNetwork.multidimAct φ (T.π k.succ *ᵥ z))
    (y_in_c : Fin d_c.inDim → ℝ) :
    rapEvalDNN T φ x y_in_c = evalDNN φ (fineToCoarseMap T x) y_in_c := by
  rw [rapEvalDNN_apply, evalDNN_apply]
  exact rapLayerState_eq_dnnLayerState_fineToCoarseMap T φ x hcomm y_in_c (Fin.last (n_L + 1))

private theorem dnnLayerState_eq_castVec {n_L : ℕ} {d : LayerDims n_L}
    (φ : ℝ → ℝ) (x : DNNParams d) (y_in : Fin d.inDim → ℝ) {k₁ k₂ : Fin (n_L + 2)}
    (hk : k₁ = k₂) :
    dnnLayerState φ x y_in k₁ =
      NeuralNetwork.castVec (congrArg d.width hk) (dnnLayerState φ x y_in k₂) := by
  subst hk
  simp

/-- Explicit final-layer recurrence for `evalDNN φ (fineToCoarseMap T x)` using the matched output
restriction matrix $\pi_{n_L + 1} = \pi_{(n_L) + 1}$ on both $W_{n_L}$ and $b_{n_L}$. -/
theorem evalDNN_fineToCoarseMap_output_layer {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (φ : ℝ → ℝ) (x : DNNParams d)
    (y_in_c : Fin d_c.inDim → ℝ) :
    evalDNN φ (fineToCoarseMap T x) y_in_c =
      NeuralNetwork.castVec (congrArg d_c.width (Fin.succ_last n_L).symm)
        (NeuralNetwork.multidimAct φ
          ((T.π (Fin.last n_L).succ * weightAt x (Fin.last n_L) *
              T.P (Fin.last n_L).castSucc) *ᵥ
            dnnLayerState φ (fineToCoarseMap T x) y_in_c (Fin.last n_L).castSucc +
            T.π (Fin.last n_L).succ *ᵥ biasAt x (Fin.last n_L))) := by
  rw [evalDNN_apply, dnnLayerState_eq_castVec _ _ _ (Fin.succ_last n_L).symm, dnnLayerState_succ,
    weightAt_fineToCoarseMap, biasAt_fineToCoarseMap]

/-- Combining subspace invariance $P_j \pi_j y_j = y_j$ with $\pi$-commutation shows that
evaluating the restricted coarse network `fineToCoarseMap T x` on $\pi_0 y^{\mathrm{in}}$ equals
$\pi_{n_L + 1} \mathrm{DNN}(x; y^{\mathrm{in}})$. -/
theorem evalDNN_fineToCoarseMap_eq_pi_mulVec {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (φ : ℝ → ℝ) (x : DNNParams d) (y_in : Fin d.inDim → ℝ)
    (hsub : ∀ j : Fin (n_L + 1),
      T.P j.castSucc *ᵥ (T.π j.castSucc *ᵥ dnnLayerState φ x y_in j.castSucc) =
        dnnLayerState φ x y_in j.castSucc)
    (hcomm : ∀ (k : Fin (n_L + 1)) (z : Fin (d.layerOut k) → ℝ),
      T.π k.succ *ᵥ NeuralNetwork.multidimAct φ z =
        NeuralNetwork.multidimAct φ (T.π k.succ *ᵥ z)) :
    evalDNN φ (fineToCoarseMap T x) (T.π 0 *ᵥ y_in) =
      T.π (Fin.last (n_L + 1)) *ᵥ evalDNN φ x y_in := by
  rw [← rapEvalDNN_eq_evalDNN_fineToCoarseMap T φ x hcomm, rapEvalDNN_apply, evalDNN_apply,
    pi_mulVec_dnnLayerState_eq_rapLayerState T φ x y_in hsub (Fin.last (n_L + 1))]

private theorem lipschitzWith_multidimAct {m : ℕ} {K : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith K φ) :
    LipschitzWith K (NeuralNetwork.multidimAct φ (d := m)) := by
  intro u v
  rw [edist_pi_def]
  refine Finset.sup_le fun i _ ↦ ?_
  calc
    edist (NeuralNetwork.multidimAct φ u i) (NeuralNetwork.multidimAct φ v i)
      = edist (φ (u i)) (φ (v i)) := by simp [NeuralNetwork.multidimAct_apply]
    _ ≤ K * edist (u i) (v i) := hφ (u i) (v i)
    _ ≤ K * edist u v := by
          gcongr
          exact edist_le_pi_edist u v i

/-- Single-layer quantitative error bound between the restricted fine state $\pi_{k+1} y_{k+1}$
and the restricted coarse DNN state $y_{k+1}^c$ when $\varphi$ is $K$-Lipschitz, decomposing the
defect into activation-commutation error, subspace-projection error $y_k - P_k \pi_k y_k$, and
propagated coarse-state error $\pi_k y_k - y_k^c$. -/
theorem norm_pi_mulVec_dnnLayerState_sub_le {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ)
    (x : DNNParams d) (y_in : Fin d.inDim → ℝ) (k : Fin (n_L + 1)) :
    let y_k := dnnLayerState φ x y_in k.castSucc
    let y_c_k := dnnLayerState φ (fineToCoarseMap T x) (T.π 0 *ᵥ y_in) k.castSucc
    let z_k := weightAt x k *ᵥ y_k + biasAt x k
    ‖T.π k.succ *ᵥ dnnLayerState φ x y_in k.succ -
        dnnLayerState φ (fineToCoarseMap T x) (T.π 0 *ᵥ y_in) k.succ‖ ≤
      ‖T.π k.succ *ᵥ NeuralNetwork.multidimAct φ z_k -
          NeuralNetwork.multidimAct φ (T.π k.succ *ᵥ z_k)‖ +
        (K : ℝ) *
          ‖(T.π k.succ * weightAt x k) *ᵥ (y_k - T.P k.castSucc *ᵥ (T.π k.castSucc *ᵥ y_k)) +
            weightAt (fineToCoarseMap T x) k *ᵥ (T.π k.castSucc *ᵥ y_k - y_c_k)‖ := by
  intro y_k y_c_k z_k
  have hc_succ :
      dnnLayerState φ (fineToCoarseMap T x) (T.π 0 *ᵥ y_in) k.succ =
        NeuralNetwork.multidimAct φ
          (T.π k.succ *ᵥ (weightAt x k *ᵥ (T.P k.castSucc *ᵥ y_c_k) + biasAt x k)) := by
    rw [dnnLayerState_succ, weightAt_fineToCoarseMap, biasAt_fineToCoarseMap,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hdiff :
      T.π k.succ *ᵥ z_k -
          T.π k.succ *ᵥ (weightAt x k *ᵥ (T.P k.castSucc *ᵥ y_c_k) + biasAt x k) =
        (T.π k.succ * weightAt x k) *ᵥ (y_k - T.P k.castSucc *ᵥ (T.π k.castSucc *ᵥ y_k)) +
          weightAt (fineToCoarseMap T x) k *ᵥ (T.π k.castSucc *ᵥ y_k - y_c_k) := by
    simp only [z_k, weightAt_fineToCoarseMap, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  rw [dnnLayerState_succ, hc_succ]
  calc
    ‖T.π k.succ *ᵥ NeuralNetwork.multidimAct φ z_k -
        NeuralNetwork.multidimAct φ
          (T.π k.succ *ᵥ (weightAt x k *ᵥ (T.P k.castSucc *ᵥ y_c_k) + biasAt x k))‖
      ≤ ‖T.π k.succ *ᵥ NeuralNetwork.multidimAct φ z_k -
          NeuralNetwork.multidimAct φ (T.π k.succ *ᵥ z_k)‖ +
        ‖NeuralNetwork.multidimAct φ (T.π k.succ *ᵥ z_k) -
          NeuralNetwork.multidimAct φ
            (T.π k.succ *ᵥ (weightAt x k *ᵥ (T.P k.castSucc *ᵥ y_c_k) + biasAt x k))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖T.π k.succ *ᵥ NeuralNetwork.multidimAct φ z_k -
          NeuralNetwork.multidimAct φ (T.π k.succ *ᵥ z_k)‖ +
        (K : ℝ) *
          ‖T.π k.succ *ᵥ z_k -
            T.π k.succ *ᵥ (weightAt x k *ᵥ (T.P k.castSucc *ᵥ y_c_k) + biasAt x k)‖ := by
          gcongr
          simpa only [dist_eq_norm] using
            (lipschitzWith_multidimAct hφ).dist_le_mul (T.π k.succ *ᵥ z_k)
              (T.π k.succ *ᵥ (weightAt x k *ᵥ (T.P k.castSucc *ᵥ y_c_k) + biasAt x k))
    _ = _ := by rw [hdiff]

end FineToCoarseRestriction

/-! ### 3. Coarse-to-Fine DNN Prolongation Derivation (Section 5.2) -/

section CoarseToFineProlongation

/-- Under layerwise projection $\pi_k P_k = I$ and commutation of $P_{k+1}$ with componentwise
activation $\varphi$, the prolonged network `prolongationMap T x_c` evaluated on $P_0 y_0^c$
produces $P_k y_k^c$ at every layer $k$. -/
theorem dnnLayerState_prolongationMap {n_L : ℕ} {d d_c : LayerDims n_L}
    {T : LayerTransferOps d d_c} (hproj : T.HasLayerProjection) (φ : ℝ → ℝ)
    (hcomm : ∀ (k : Fin (n_L + 1)) (z_c : Fin (d_c.layerOut k) → ℝ),
      T.P k.succ *ᵥ NeuralNetwork.multidimAct φ z_c =
        NeuralNetwork.multidimAct φ (T.P k.succ *ᵥ z_c))
    (x_c : DNNParams d_c) (y_in_c : Fin d_c.inDim → ℝ) (k : Fin (n_L + 2)) :
    dnnLayerState φ (prolongationMap T x_c) (T.P 0 *ᵥ y_in_c) k =
      T.P k *ᵥ dnnLayerState φ x_c y_in_c k := by
  induction k using Fin.induction with
  | zero =>
      rw [dnnLayerState_zero, dnnLayerState_zero]
  | succ j ih =>
      have h1 : T.π j.castSucc *ᵥ (T.P j.castSucc *ᵥ dnnLayerState φ x_c y_in_c j.castSucc) =
          dnnLayerState φ x_c y_in_c j.castSucc := by
        rw [Matrix.mulVec_mulVec, T.hasLayerProjection_iff.mp hproj j.castSucc, Matrix.one_mulVec]
      have hW :
          (T.P j.succ * weightAt x_c j * T.π j.castSucc) *ᵥ
              (T.P j.castSucc *ᵥ dnnLayerState φ x_c y_in_c j.castSucc) =
            T.P j.succ *ᵥ (weightAt x_c j *ᵥ dnnLayerState φ x_c y_in_c j.castSucc) := by
        rw [← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec]
      rw [dnnLayerState_succ, dnnLayerState_succ, weightAt_prolongationMap,
        biasAt_prolongationMap, ih, hW, ← Matrix.mulVec_add, ← hcomm j]

/-- Under `T.HasLayerProjection` and $P$-commutation with $\varphi$, forward evaluation of the
prolonged network `prolongationMap T x_c` on $P_0 y^{\mathrm{in}}_c$ equals
$P_{n_L + 1} \mathrm{DNN}_c(x_c; y^{\mathrm{in}}_c)$. -/
theorem evalDNN_prolongationMap {n_L : ℕ} {d d_c : LayerDims n_L}
    {T : LayerTransferOps d d_c} (hproj : T.HasLayerProjection) (φ : ℝ → ℝ)
    (hcomm : ∀ (k : Fin (n_L + 1)) (z_c : Fin (d_c.layerOut k) → ℝ),
      T.P k.succ *ᵥ NeuralNetwork.multidimAct φ z_c =
        NeuralNetwork.multidimAct φ (T.P k.succ *ᵥ z_c))
    (x_c : DNNParams d_c) (y_in_c : Fin d_c.inDim → ℝ) :
    evalDNN φ (prolongationMap T x_c) (T.P 0 *ᵥ y_in_c) =
      T.P (Fin.last (n_L + 1)) *ᵥ evalDNN φ x_c y_in_c := by
  rw [evalDNN_apply, evalDNN_apply]
  exact dnnLayerState_prolongationMap hproj φ hcomm x_c y_in_c (Fin.last (n_L + 1))

/-- Piecewise-constant aggregation prolongation commutes with every activation function $\varphi$
whenever the aggregates partition the fine layer neurons, so `dnnLayerState_prolongationMap`
applies without restriction on $\varphi$. -/
theorem dnnLayerState_prolongationMap_of_aggPartition {n_L : ℕ} {d d_c : LayerDims n_L}
    {T : LayerTransferOps d d_c} (hproj : T.HasLayerProjection)
    (G : ∀ k : Fin (n_L + 1), Fin (d_c.layerOut k) → Finset (Fin (d.layerOut k)))
    (hpart : ∀ k : Fin (n_L + 1), Matrix.IsAggregatePartition (G k))
    (hP : ∀ k : Fin (n_L + 1), T.P k.succ = Matrix.aggProlongation (G k))
    (φ : ℝ → ℝ) (x_c : DNNParams d_c) (y_in_c : Fin d_c.inDim → ℝ) (k : Fin (n_L + 2)) :
    dnnLayerState φ (prolongationMap T x_c) (T.P 0 *ᵥ y_in_c) k =
      T.P k *ᵥ dnnLayerState φ x_c y_in_c k := by
  refine dnnLayerState_prolongationMap hproj φ (fun j z_c ↦ ?_) x_c y_in_c k
  rw [hP j]
  ext i
  rcases (Matrix.isAggregatePartition_iff (G j)).mp (hpart j) with ⟨hfam, hcov⟩
  rcases hcov i with ⟨c, hic⟩
  rw [hfam.aggProlongation_mulVec_of_mem _ hic, NeuralNetwork.multidimAct_apply,
    NeuralNetwork.multidimAct_apply, hfam.aggProlongation_mulVec_of_mem _ hic]

private theorem mulVec_comm_of_eq {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (φ : ℝ → ℝ) {k₁ k₂ : Fin (n_L + 2)} (hk : k₁ = k₂)
    (h : ∀ z_c : Fin (d_c.width k₂) → ℝ,
      T.P k₂ *ᵥ NeuralNetwork.multidimAct φ z_c =
        NeuralNetwork.multidimAct φ (T.P k₂ *ᵥ z_c))
    (z_c : Fin (d_c.width k₁) → ℝ) :
    T.P k₁ *ᵥ NeuralNetwork.multidimAct φ z_c =
      NeuralNetwork.multidimAct φ (T.P k₁ *ᵥ z_c) := by
  subst hk
  exact h z_c

/-- When input and output layers are uncoarsened (`d.inDim = d_c.inDim`, `d.outDim = d_c.outDim`,
with $P_0$ and $P_{n_L + 1}$ acting as identities) and hidden-layer prolongations $P_1, \dots,
P_{n_L}$ commute with $\varphi$, prolonging `x_c` preserves `evalDNN` identically on every input. -/
theorem evalDNN_prolongationMap_of_uncoarsened_io {n_L : ℕ} {d d_c : LayerDims n_L}
    {T : LayerTransferOps d d_c} (hproj : T.HasLayerProjection)
    (hin : d.inDim = d_c.inDim) (hout : d.outDim = d_c.outDim)
    (hP_in : ∀ v : Fin d_c.inDim → ℝ, T.P 0 *ᵥ v = NeuralNetwork.castVec hin v)
    (hP_out : ∀ v : Fin d_c.outDim → ℝ,
      T.P (Fin.last (n_L + 1)) *ᵥ v = NeuralNetwork.castVec hout v)
    (φ : ℝ → ℝ)
    (hcomm_hid : ∀ (k : Fin n_L) (z_c : Fin (d_c.layerOut k.castSucc) → ℝ),
      T.P k.castSucc.succ *ᵥ NeuralNetwork.multidimAct φ z_c =
        NeuralNetwork.multidimAct φ (T.P k.castSucc.succ *ᵥ z_c))
    (x_c : DNNParams d_c) (y_in : Fin d.inDim → ℝ) :
    evalDNN φ (prolongationMap T x_c) y_in =
      NeuralNetwork.castVec hout (evalDNN φ x_c (NeuralNetwork.castVec hin.symm y_in)) := by
  have hcomm_all : ∀ (k : Fin (n_L + 1)) (z_c : Fin (d_c.layerOut k) → ℝ),
      T.P k.succ *ᵥ NeuralNetwork.multidimAct φ z_c =
        NeuralNetwork.multidimAct φ (T.P k.succ *ᵥ z_c) := by
    refine Fin.lastCases ?_ ?_
    · intro z_c
      refine mulVec_comm_of_eq T φ (Fin.succ_last n_L) (fun v ↦ ?_) z_c
      rw [hP_out, hP_out, NeuralNetwork.castVec_multidimAct]
    · intro k z_c
      exact hcomm_hid k z_c
  have hin_round : T.P 0 *ᵥ NeuralNetwork.castVec hin.symm y_in = y_in := by
    rw [hP_in, NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl]
  conv_lhs => rw [← hin_round]
  rw [evalDNN_prolongationMap hproj φ hcomm_all x_c, hP_out]

/-- Under uncoarsened input/output layers (`P_0 = I`, `P_{n_L + 1} = I`) and hidden-layer
commutation with $\varphi$, the coarse neural network objective on the fine training dataset equals
the exact Galerkin coarse functional `galerkinCoarseObj (prolongationMap T) (dnnObj φ y_in L)`. -/
theorem dnnObj_eq_galerkinCoarseObj_of_uncoarsened_io {n_L N : ℕ} {d d_c : LayerDims n_L}
    {T : LayerTransferOps d d_c} (hproj : T.HasLayerProjection)
    (hin : d.inDim = d_c.inDim) (hout : d.outDim = d_c.outDim)
    (hP_in : ∀ v : Fin d_c.inDim → ℝ, T.P 0 *ᵥ v = NeuralNetwork.castVec hin v)
    (hP_out : ∀ v : Fin d_c.outDim → ℝ,
      T.P (Fin.last (n_L + 1)) *ᵥ v = NeuralNetwork.castVec hout v)
    (φ : ℝ → ℝ)
    (hcomm_hid : ∀ (k : Fin n_L) (z_c : Fin (d_c.layerOut k.castSucc) → ℝ),
      T.P k.castSucc.succ *ᵥ NeuralNetwork.multidimAct φ z_c =
        NeuralNetwork.multidimAct φ (T.P k.castSucc.succ *ᵥ z_c))
    (y_in : Fin N → Fin d.inDim → ℝ) (L : Fin N → (Fin d.outDim → ℝ) → ℝ) :
    dnnObj φ (fun s ↦ NeuralNetwork.castVec hin.symm (y_in s))
        (fun s v_c ↦ L s (NeuralNetwork.castVec hout v_c)) =
      galerkinCoarseObj (prolongationMap T) (dnnObj φ y_in L) := by
  ext x_c
  rw [galerkinCoarseObj_apply, dnnObj_apply, dnnObj_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [evalDNN_prolongationMap_of_uncoarsened_io hproj hin hout hP_in hP_out φ hcomm_hid x_c
    (y_in s)]

end CoarseToFineProlongation

/-! ### 4. Adjointness $R = P^T$, Projection $\Pi P = I$, and Multi-Layer Witness (Section 5.3) -/

section AdjointnessAndProjection

/-- Coordinate inner-product identity for layerwise bias vectors under `prolongationMap` and
`restrictionMap`: $\sum_k b_k^T (P_{k+1} b_k^c) = \sum_k (b_k^c)^T (P_{k+1}^T b_k)$. -/
theorem inner_bias_prolongationMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (x : DNNParams d) (x_c : DNNParams d_c) :
    (∑ k : Fin (n_L + 1), ∑ i : Fin (d.layerOut k),
        biasAt x k i * biasAt (prolongationMap T x_c) k i) =
      ∑ k : Fin (n_L + 1), ∑ i_c : Fin (d_c.layerOut k),
        biasAt x_c k i_c * biasAt (restrictionMap T x) k i_c := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [biasAt_prolongationMap, biasAt_restrictionMap, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i_c _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Frobenius coordinate inner-product identity for layerwise weight matrices under
`prolongationMap` and `restrictionMap`:
$\sum_{k,r,s} (W_k)_{r,s} (P_{k+1} W_k^c \pi_k)_{r,s} =
\sum_{k,r_c,s_c} (W_k^c)_{r_c,s_c} (P_{k+1}^T W_k \pi_k^T)_{r_c,s_c}$. -/
theorem inner_weight_prolongationMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (x : DNNParams d) (x_c : DNNParams d_c) :
    (∑ k : Fin (n_L + 1), ∑ r : Fin (d.layerOut k), ∑ s : Fin (d.layerIn k),
        weightAt x k r s * weightAt (prolongationMap T x_c) k r s) =
      ∑ k : Fin (n_L + 1), ∑ r_c : Fin (d_c.layerOut k), ∑ s_c : Fin (d_c.layerIn k),
        weightAt x_c k r_c s_c * weightAt (restrictionMap T x) k r_c s_c := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hLHS :
      (∑ r : Fin (d.layerOut k), ∑ s : Fin (d.layerIn k),
          weightAt x k r s * weightAt (prolongationMap T x_c) k r s) =
        ∑ r : Fin (d.layerOut k), ∑ s : Fin (d.layerIn k),
          ∑ r_c : Fin (d_c.layerOut k), ∑ s_c : Fin (d_c.layerIn k),
            weightAt x k r s * T.P k.succ r r_c * weightAt x_c k r_c s_c *
              T.π k.castSucc s_c s := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [weightAt_prolongationMap, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s_c _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r_c _ ↦ ?_
    ring
  have hRHS :
      (∑ r_c : Fin (d_c.layerOut k), ∑ s_c : Fin (d_c.layerIn k),
          weightAt x_c k r_c s_c * weightAt (restrictionMap T x) k r_c s_c) =
        ∑ r_c : Fin (d_c.layerOut k), ∑ s_c : Fin (d_c.layerIn k),
          ∑ r : Fin (d.layerOut k), ∑ s : Fin (d.layerIn k),
            weightAt x k r s * T.P k.succ r r_c * weightAt x_c k r_c s_c *
              T.π k.castSucc s_c s := by
    refine Finset.sum_congr rfl fun r_c _ ↦ Finset.sum_congr rfl fun s_c _ ↦ ?_
    rw [weightAt_restrictionMap, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.transpose_apply]
    ring
  rw [hLHS, hRHS]
  rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r_c _ ↦ ?_
  rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm, Finset.sum_comm]

/-- Hilbert-space inner product adjointness identity
$\langle x, P x_c \rangle = \langle R x, x_c \rangle$ on unrolled DNN parameter spaces. -/
theorem inner_prolongationMap_eq_inner_restrictionMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) (x : DNNParams d) (x_c : DNNParams d_c) :
    ⟪x, prolongationMap T x_c⟫_ℝ = ⟪restrictionMap T x, x_c⟫_ℝ := by
  rw [inner_dnnParams_eq_sum, inner_dnnParams_eq_sum, inner_weight_prolongationMap,
    inner_bias_prolongationMap]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun r_c _ ↦ Finset.sum_congr rfl fun s_c _ ↦ mul_comm _ _
  · refine Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun i_c _ ↦ mul_comm _ _

/-- The parameter-space gradient restriction operator `restrictionMap T` equals the Hilbert-space
adjoint `(prolongationMap T).adjoint` ($R = P^T$). -/
theorem restrictionMap_eq_adjoint_prolongationMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) :
    restrictionMap T = (prolongationMap T).adjoint := by
  ext1 x
  refine ext_inner_right ℝ fun x_c ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_prolongationMap_eq_inner_restrictionMap]

/-- Dual adjoint identity `(restrictionMap T).adjoint = prolongationMap T` ($R^T = P$). -/
theorem adjoint_restrictionMap_eq_prolongationMap {n_L : ℕ} {d d_c : LayerDims n_L}
    (T : LayerTransferOps d d_c) :
    (restrictionMap T).adjoint = prolongationMap T := by
  rw [restrictionMap_eq_adjoint_prolongationMap, ContinuousLinearMap.adjoint_adjoint]

/-- Concrete constant-width architecture (`n_L = 1`, fine width `2`, coarse width `1`) satisfying
`T.HasLayerProjection` on every layer for which the literal unshifted bias formula $P_k^T b_k$ in
`paperRawRestrictionMap T` fails to equal `(prolongationMap T).adjoint`. -/
theorem exists_paperRawRestrictionMap_ne_adjoint :
    ∃ T : LayerTransferOps (uniformLayerDims 1 2) (uniformLayerDims 1 1),
      T.HasLayerProjection ∧ paperRawRestrictionMap T ≠ (prolongationMap T).adjoint := by
  let T : LayerTransferOps (uniformLayerDims 1 2) (uniformLayerDims 1 1) :=
    { π := fun k ↦
        if k = 0 then Matrix.of fun (_ : Fin 1) (i : Fin 2) ↦ if i = 0 then 1 else 0
        else Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 2 : ℝ)
      P := fun k ↦
        if k = 0 then Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 1 else 0
        else Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ) }
  refine ⟨T, ?_, ?_⟩
  · rw [LayerTransferOps.hasLayerProjection_iff]
    intro k
    ext r s
    fin_cases r
    fin_cases s
    by_cases hk : k = 0
    · subst hk
      simp [T, Matrix.mul_apply]
    · simp [T, hk, Matrix.mul_apply]
  · intro heq
    rw [← restrictionMap_eq_adjoint_prolongationMap] at heq
    let x : DNNParams (uniformLayerDims 1 2) :=
      mkDNNParams (fun _ ↦ 0) (fun k i ↦ if k = 0 ∧ i = 1 then 1 else 0)
    have hval := congrArg (fun op ↦ biasAt (op x) 0 0) heq
    simp only [T, x, biasAt_paperRawRestrictionMap, biasAt_restrictionMap, biasAt_mkDNNParams,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply] at hval
    norm_num at hval

/-- Under `T.HasLayerProjection`, `fineToCoarseMap T` is a left inverse to `prolongationMap T` on
`DNNParams d_c` ($\Pi (P x_c) = x_c$). -/
theorem fineToCoarseMap_prolongationMap {n_L : ℕ} {d d_c : LayerDims n_L}
    {T : LayerTransferOps d d_c} (hproj : T.HasLayerProjection) (x_c : DNNParams d_c) :
    fineToCoarseMap T (prolongationMap T x_c) = x_c := by
  have hπP := T.hasLayerProjection_iff.mp hproj
  refine DNNParams.ext (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [weightAt_fineToCoarseMap, weightAt_prolongationMap]
    calc
      T.π k.succ * (T.P k.succ * weightAt x_c k * T.π k.castSucc) * T.P k.castSucc
        = (T.π k.succ * T.P k.succ) * weightAt x_c k * (T.π k.castSucc * T.P k.castSucc) := by
            simp only [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin (d_c.layerOut k)) (Fin (d_c.layerOut k)) ℝ) * weightAt x_c k *
            (1 : Matrix (Fin (d_c.layerIn k)) (Fin (d_c.layerIn k)) ℝ) := by
            rw [hπP k.succ, hπP k.castSucc]
      _ = weightAt x_c k := by rw [Matrix.one_mul, Matrix.mul_one]
  · rw [biasAt_fineToCoarseMap, biasAt_prolongationMap, Matrix.mulVec_mulVec, hπP k.succ,
      Matrix.one_mulVec]

/-- Under `T.HasLayerProjection`, `(fineToCoarseMap T).comp (prolongationMap T)` equals the
identity continuous linear map on `DNNParams d_c` ($\Pi P = I$). -/
theorem fineToCoarseMap_comp_prolongationMap {n_L : ℕ} {d d_c : LayerDims n_L}
    {T : LayerTransferOps d d_c} (hproj : T.HasLayerProjection) :
    (fineToCoarseMap T).comp (prolongationMap T) = ContinuousLinearMap.id ℝ (DNNParams d_c) := by
  ext1 x_c
  exact fineToCoarseMap_prolongationMap hproj x_c

/-- Under `T.HasLayerProjection`, `prolongationMap T` is injective and `fineToCoarseMap T` is
surjective. -/
theorem injective_prolongationMap_and_surjective_fineToCoarseMap {n_L : ℕ} {d d_c : LayerDims n_L}
    {T : LayerTransferOps d d_c} (hproj : T.HasLayerProjection) :
    Function.Injective (prolongationMap T) ∧ Function.Surjective (fineToCoarseMap T) := by
  have hleft : Function.LeftInverse (fineToCoarseMap T) (prolongationMap T) :=
    fineToCoarseMap_prolongationMap hproj
  exact ⟨hleft.injective, hleft.surjective⟩

/-- Under `T.HasLayerProjection`, the coarse-space operator
`Q = coarseProjector (fineToCoarseMap T) (prolongationMap T)` is an idempotent continuous linear
projection ($Q^2 = Q$). -/
theorem isIdempotentElem_coarseProjector_dnn {n_L : ℕ} {d d_c : LayerDims n_L}
    {T : LayerTransferOps d d_c} (hproj : T.HasLayerProjection) :
    IsIdempotentElem (coarseProjector (fineToCoarseMap T) (prolongationMap T)) := by
  change (coarseProjector (fineToCoarseMap T) (prolongationMap T)).comp
      (coarseProjector (fineToCoarseMap T) (prolongationMap T)) =
    coarseProjector (fineToCoarseMap T) (prolongationMap T)
  rw [coarseProjector_def]
  calc
    ((prolongationMap T).comp (fineToCoarseMap T)).comp
        ((prolongationMap T).comp (fineToCoarseMap T))
      = (prolongationMap T).comp
          (((fineToCoarseMap T).comp (prolongationMap T)).comp (fineToCoarseMap T)) := rfl
    _ = (prolongationMap T).comp
          ((ContinuousLinearMap.id ℝ (DNNParams d_c)).comp (fineToCoarseMap T)) := by
          rw [fineToCoarseMap_comp_prolongationMap hproj]
    _ = (prolongationMap T).comp (fineToCoarseMap T) := by rw [ContinuousLinearMap.id_comp]

/-- Explicit 1-hidden-layer (`n_L = 1`) architecture specification with input width `n_in`, hidden
width `n_hid`, and output width `n_out`. -/
abbrev twoLayerDims (n_in n_hid n_out : ℕ) : LayerDims 1 where
  width
    | ⟨0, _⟩ => n_in
    | ⟨1, _⟩ => n_hid
    | ⟨_ + 2, _⟩ => n_out

/-- Non-degenerate multi-layer intended-domain witness (`2 → 4 → 1` fine network coarsened to a
`2 → 2 → 1` coarse network via pairwise hidden-neuron aggregation) jointly satisfying
`T.HasLayerProjection`, strict parameter reduction (`9 < 17`), $R = P^T$, $\Pi P = I$, $Q^2 = Q$,
exact forward-pass preservation for every activation $\varphi$, exact Galerkin objective agreement,
and non-zero ReLU evaluation. -/
theorem exists_twoLayer_transfer_witness :
    let d_f := twoLayerDims 2 4 1
    let d_c := twoLayerDims 2 2 1
    ∃ (T : LayerTransferOps d_f d_c) (x_c : DNNParams d_c),
      d_c.paramCount < d_f.paramCount ∧
      T.HasLayerProjection ∧
      restrictionMap T = (prolongationMap T).adjoint ∧
      (fineToCoarseMap T).comp (prolongationMap T) = ContinuousLinearMap.id ℝ (DNNParams d_c) ∧
      IsIdempotentElem (coarseProjector (fineToCoarseMap T) (prolongationMap T)) ∧
      prolongationMap T x_c ≠ 0 ∧
      evalDNN NeuralNetwork.relu x_c ![1, -1] ≠ 0 ∧
      (∀ (φ : ℝ → ℝ) (u_c : DNNParams d_c) (y_in : Fin 2 → ℝ),
        evalDNN φ (prolongationMap T u_c) y_in = evalDNN φ u_c y_in) ∧
      (∀ {N : ℕ} (φ : ℝ → ℝ) (y_in : Fin N → Fin 2 → ℝ) (L : Fin N → (Fin 1 → ℝ) → ℝ),
        dnnObj φ y_in L = galerkinCoarseObj (prolongationMap T) (dnnObj φ y_in L)) := by
  intro d_f d_c
  let T : LayerTransferOps d_f d_c :=
    { π := fun k ↦
        match k with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ =>
            Matrix.of fun (j : Fin 2) (i : Fin 4) ↦ if i.val / 2 = j.val then (1 / 2 : ℝ) else 0
        | ⟨_ + 2, _⟩ => 1
      P := fun k ↦
        match k with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ =>
            Matrix.of fun (i : Fin 4) (j : Fin 2) ↦ if i.val / 2 = j.val then (1 : ℝ) else 0
        | ⟨_ + 2, _⟩ => 1 }
  let x_c : DNNParams d_c :=
    mkDNNParams (fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ))
  have hproj : T.HasLayerProjection := by
    rw [LayerTransferOps.hasLayerProjection_iff]
    intro k
    fin_cases k
    · exact Matrix.one_mul 1
    · ext r s
      fin_cases r <;> fin_cases s <;>
        simp [T, d_f, d_c, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    · exact Matrix.one_mul 1
  have hcomm_hid : ∀ (φ : ℝ → ℝ) (k : Fin 1) (z_c : Fin (d_c.layerOut k.castSucc) → ℝ),
      T.P k.castSucc.succ *ᵥ NeuralNetwork.multidimAct φ z_c =
        NeuralNetwork.multidimAct φ (T.P k.castSucc.succ *ᵥ z_c) := by
    intro φ k z_c
    fin_cases k
    ext i
    fin_cases i <;>
      simp [T, d_c, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        NeuralNetwork.multidimAct_apply]
  have heval : ∀ (φ : ℝ → ℝ) (u_c : DNNParams d_c) (y_in : Fin 2 → ℝ),
      evalDNN φ (prolongationMap T u_c) y_in = evalDNN φ u_c y_in := by
    intro φ u_c y_in
    simpa only [NeuralNetwork.castVec_rfl] using
      evalDNN_prolongationMap_of_uncoarsened_io hproj rfl rfl
        (fun v ↦ by simp [T, NeuralNetwork.castVec_rfl])
        (fun v ↦ by simp [T, Fin.last, NeuralNetwork.castVec_rfl])
        φ (hcomm_hid φ) u_c y_in
  refine ⟨T, x_c, ?_, hproj, restrictionMap_eq_adjoint_prolongationMap T,
    fineToCoarseMap_comp_prolongationMap hproj, isIdempotentElem_coarseProjector_dnn hproj,
    ?_, ?_, heval, ?_⟩
  · rw [LayerDims.paramCount_def, LayerDims.paramCount_def]
    decide
  · intro hzero
    have hxc : x_c = 0 := by
      rw [← fineToCoarseMap_prolongationMap hproj x_c, hzero, map_zero]
    have hb := congrArg (fun p ↦ biasAt p 0 ⟨0, by decide⟩) hxc
    simp [x_c] at hb
  · intro hev
    have h0 := congrFun hev ⟨0, by decide⟩
    simp only [evalDNN_apply, Fin.last, x_c, Pi.zero_apply] at h0
    change dnnLayerState NeuralNetwork.relu x_c ![1, -1] (1 : Fin 2).succ ⟨0, by decide⟩ = 0 at h0
    rw [dnnLayerState_succ] at h0
    have h1 : dnnLayerState NeuralNetwork.relu x_c ![1, -1] (1 : Fin 2).castSucc =
        dnnLayerState NeuralNetwork.relu x_c ![1, -1] (0 : Fin 2).succ := rfl
    rw [h1, dnnLayerState_succ] at h0
    simp only [Fin.castSucc_zero, dnnLayerState_zero, x_c, weightAt_mkDNNParams,
      biasAt_mkDNNParams, NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Pi.add_apply, NeuralNetwork.relu_def] at h0
    change max (∑ _ : Fin 2, (1 : ℝ) * max (∑ j : Fin 2, (1 : ℝ) * ![1, -1] j + 1) 0 + 1)
      0 = 0 at h0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0
  · intro N φ y_in L
    simpa only [NeuralNetwork.castVec_rfl] using
      dnnObj_eq_galerkinCoarseObj_of_uncoarsened_io hproj rfl rfl
        (fun v ↦ by simp [T, NeuralNetwork.castVec_rfl])
        (fun v ↦ by simp [T, Fin.last, NeuralNetwork.castVec_rfl])
        φ (hcomm_hid φ) y_in L

end AdjointnessAndProjection

end Papers.arxiv_2211_06515
