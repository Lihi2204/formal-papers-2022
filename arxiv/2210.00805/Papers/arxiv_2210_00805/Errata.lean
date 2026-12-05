module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Karner, Vladimir Kazeev, Philipp
   Christian Petersen, "Limitations of neural network training due to numerical instability of
   backpropagation", arXiv:2210.00805 (v4), https://arxiv.org/abs/2210.00805. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.AffinePieces
public import Papers.arxiv_2210_00805.GradientDescent
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import all Papers.arxiv_2210_00805.GradientDescent
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Literal Source Claims and Joint-Hypothesis Witnesses

Standard-Lean-axiom counterexamples to the two literal source issues remaining in Karner, Kazeev,
and Petersen (`arXiv:2210.00805v4`), plus an unconditional non-degenerate joint witness for
Assumptions A and B:
1. `erratum_lem_one_literal_false` (`\label{lem:1}`, `theory.tex:21–27`: `[0, 1]` vs `[0, c]`);
2. `erratum_thm_full_iteration_index_false` (`\label{thm:numberofpiecesinfulliteration}`,
   `theory.tex:107–122`: `n` vs `n + 1` under 1-based indexing);
3. `gd_hypotheses_joint_witness` (joint non-vacuity witness on `counterexANN`).
-/

public section

namespace Papers.arxiv_2210_00805

open NeuralNetwork MeasureTheory ProbabilityTheory

/-! ### 1. Counterexample to Literal Lemma 3.1 -/

section ErratumLemOne

private lemma Icc_zero_one_sep_id {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    {x ∈ Set.Icc (0 : ℝ) 1 | id x = y} = {y} := by
  ext x; simp only [Set.mem_sep_iff, id_eq, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hy, h⟩⟩

/-- Literal Lemma 3.1 (`\label{lem:1}`, `theory.tex:21–27`) fails when the preimage set is
`[0, 1]` instead of `[0, c]`: for `c = 1/2`, `h = id`, `t = 1`, `A = [0, 1]`,
`ENNReal.ofReal (c * 1) = 1/2 < 1 = volume A * t`. -/
theorem erratum_lem_one_literal_false :
    ∃ (c : ℝ) (h : ℝ → ℝ) (t : ℕ) (A : Set ℝ),
      0 < c ∧ IsAffineOn h (Set.Icc 0 c) ∧ LipschitzOnWith 1 h (Set.Icc 0 c) ∧
      MeasurableSet A ∧
      (∀ y ∈ A, (t : ℕ∞) ≤ {x ∈ Set.Icc (0 : ℝ) 1 | h x = y}.encard) ∧
      ENNReal.ofReal (c * 1) < MeasureTheory.volume A * (t : ENNReal) := by
  refine ⟨1 / 2, id, 1, Set.Icc (0 : ℝ) 1, by norm_num,
    isAffineOn_affineMap (AffineMap.id ℝ ℝ) _, LipschitzWith.id.lipschitzOnWith,
    measurableSet_Icc, fun y hy ↦ ?_, ?_⟩
  · rw [Icc_zero_one_sep_id hy, Set.encard_singleton]; simp
  · rw [Real.volume_Icc]; norm_num

end ErratumLemOne

/-! ### 2. Counterexample to Literal Theorem 3.6
and Joint Non-Vacuity Witness -/

section ErratumThmFullIteration

/-- Concrete 2-layer ReLU neural network with dimension tuple `[1, 3, 1]` (`dims.sum = 5`)
having breakpoints at `1/4`, `1/2`, and `3/4` along `[0, 1]`. -/
@[expose] noncomputable def counterexANN : ANN :=
  ANN.mk 1 1 (ANNChain.cons ⟨Matrix.of fun _ _ ↦ (-1 : ℝ), ![1 / 4, 1 / 2, 3 / 4]⟩
    (ANNChain.single ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩))

/-- Unit interval domain `[0, 1]` in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def counterexDom : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}

@[simp] lemma mem_counterexDom_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ counterexDom ↔ x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Unit-length line segment from `0` to `1` in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def counterexSeg : LineSegment 1 :=
  ⟨0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 1, by simp [PiLp.norm_single], zero_lt_one⟩

@[simp] lemma counterexSeg_len : counterexSeg.len = 1 := rfl

lemma counterexSeg_coordAffineMap (t : ℝ) :
    counterexSeg.coordAffineMap t = fun _ : Fin 1 ↦ t := by
  ext i; fin_cases i; simp [LineSegment.coordAffineMap_apply, LineSegment.eval_def, counterexSeg]

lemma counterexSeg_set_subset : counterexSeg.set ⊆ counterexDom := by
  rintro x ⟨t, ht, rfl⟩; rw [mem_counterexDom_iff]
  simpa [LineSegment.eval_def, counterexSeg] using ht

@[simp] theorem inDim_counterexANN : counterexANN.inDim = 1 := rfl
@[simp] theorem outDim_counterexANN : counterexANN.outDim = 1 := rfl
@[simp] theorem length_counterexANN : counterexANN.length = 2 := rfl
@[simp] theorem dimAt_counterexANN_one : counterexANN.dimAt 1 = 3 := rfl
@[simp] theorem dims_counterexANN : counterexANN.dims = [1, 3, 1] := rfl
theorem sum_dims_counterexANN : counterexANN.dims.sum = 5 := by decide

theorem hasPosDims_counterexANN : counterexANN.HasPosDims := by
  rw [ANN.hasPosDims_def, dims_counterexANN]
  intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> decide

private lemma counterexLayer0_eval (x : Fin counterexANN.inDim → ℝ)
    (k : Fin (counterexANN.dimAt 1)) :
    (counterexANN.layerAt 0).eval x k =
      (![(1 / 4 : ℝ), 1 / 2, 3 / 4] (k.cast dimAt_counterexANN_one)) -
        x (Fin.cast inDim_counterexANN.symm 0) := by
  rw [ANN.layerAt_mk]
  change (⟨Matrix.of fun _ _ ↦ (-1 : ℝ), ![1 / 4, 1 / 2, 3 / 4]⟩ : AffineLayer 1 3).eval
    (x ∘ Fin.cast inDim_counterexANN.symm) (k.cast dimAt_counterexANN_one) = _
  simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_one, Fin.isValue, Function.comp_apply]; ring

/-- Explicit piecewise-linear formula for `counterexANN.realize relu`. -/
theorem counterexANN_realize_apply (x : Fin counterexANN.inDim → ℝ) :
    counterexANN.realize relu x ((0 : Fin 1).cast outDim_counterexANN.symm) =
      relu (1 / 4 - x (Fin.cast inDim_counterexANN.symm (0 : Fin 1))) +
        relu (1 / 2 - x (Fin.cast inDim_counterexANN.symm (0 : Fin 1))) +
        relu (3 / 4 - x (Fin.cast inDim_counterexANN.symm (0 : Fin 1))) := by
  change (ANNChain.cons ⟨Matrix.of fun _ _ ↦ (-1 : ℝ), ![1 / 4, 1 / 2, 3 / 4]⟩
    (ANNChain.single ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0⟩)).realize relu
    (fun i : Fin 1 ↦ x (Fin.cast inDim_counterexANN.symm i)) (0 : Fin 1) = _
  simp only [ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, add_zero, one_mul,
    Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue, multidimAct_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]; ring_nf

private lemma actMask_counterexANN_zero (k : Fin (counterexANN.dimAt 1)) :
    actMask counterexANN 1 0 k = 1 := by
  rw [actMask_of_mem le_rfl counterexANN.one_le_length,
    congrFun (preact_one counterexANN 0) k, counterexLayer0_eval]
  simp only [Pi.zero_apply, sub_zero, ite_eq_left_iff, not_le]
  intro hlt; exfalso; rcases k with ⟨v, hv⟩; have hv3 : v < 3 := hv
  interval_cases v <;> norm_num at hlt

private lemma backpropDeltaSample_counterexANN_two :
    backpropDeltaSample counterexANN squareLoss 0 0 2 ⟨0, by decide⟩ = 3 := by
  have hreal0 : counterexANN.realize relu 0 ((0 : Fin 1).cast outDim_counterexANN.symm) =
      3 / 2 := by
    rw [counterexANN_realize_apply]; simp only [Pi.zero_apply, sub_zero]
    rw [relu_eq_self_of_nonneg (by norm_num), relu_eq_self_of_nonneg (by norm_num),
      relu_eq_self_of_nonneg (by norm_num)]; norm_num
  change backpropDeltaSample counterexANN squareLoss 0 0 counterexANN.length ⟨0, by decide⟩ = 3
  rw [backpropDeltaSample_length counterexANN squareLoss 0 0 zero_lt_one ⟨0, by decide⟩]
  change deriv (squareLoss 0)
    (counterexANN.realize relu 0 ((0 : Fin 1).cast outDim_counterexANN.symm)) = 3
  rw [hreal0, deriv_squareLoss]; norm_num

/-- Every hidden neuron of `counterexANN` has exact bias gradient update `3` at `(0, 0)`. -/
theorem counterexANN_exactBiasUpdate (k : Fin (counterexANN.dimAt 1)) :
    exactBiasUpdate counterexANN squareLoss (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0) 1 k = 3 := by
  have heq : exactBiasUpdate counterexANN squareLoss (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0) 1 k =
      backpropDeltaSample counterexANN squareLoss 0 0 1 k := by
    rw [exactBiasUpdate_def]; simp; rfl
  rw [heq, backpropDeltaSample_step counterexANN squareLoss 0 0 le_rfl (by decide) k]
  have hdim2 : counterexANN.dimAt 2 = 1 := rfl
  have hsum : (∑ r : Fin (counterexANN.dimAt 2), (counterexANN.layerAt 1).weight r k *
      backpropDeltaSample counterexANN squareLoss 0 0 2 r) = 3 := by
    refine (Fintype.sum_equiv (finCongr hdim2) _ (fun r : Fin 1 ↦
      (counterexANN.layerAt 1).weight (r.cast hdim2.symm) k *
        backpropDeltaSample counterexANN squareLoss 0 0 2 (r.cast hdim2.symm))
      fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_one]
    have hw : (counterexANN.layerAt 1).weight ⟨0, by decide⟩ k = 1 := rfl
    exact (congrArg (· * backpropDeltaSample counterexANN squareLoss 0 0 2 ⟨0, by decide⟩)
      hw).trans (by rw [one_mul, backpropDeltaSample_counterexANN_two])
  rw [hsum, actMask_counterexANN_zero k, one_mul]

/-- Every first-layer weight gradient update of `counterexANN` vanishes at `X = 0`. -/
theorem counterexANN_exactWeightUpdate (k : Fin (counterexANN.dimAt 1))
    (m : Fin (counterexANN.dimAt 0)) :
    exactWeightUpdate counterexANN squareLoss (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0) 1 k m = 0 := by
  rw [exactWeightUpdate_one counterexANN squareLoss (fun _ _ ↦ 0) (fun _ ↦ 0) k m]; simp

/-- Every single-step noise realization `ω` satisfies `AssumptionA` on `counterexANN`. -/
theorem counterexANN_assumptionA (ω : StepSampleSpace counterexANN) :
    AssumptionA counterexANN squareLoss (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0) 1000
      (fun _ ↦ 1) counterexDom 1 1 (stepBiasNoise ω) (stepWeightNoise ω) := by
  constructor
  · have hlen1 : counterexANN.length - 1 = 1 := rfl
    have hsum_eq : (∑ j : Fin (counterexANN.length - 1),
        ∑ k : Fin (counterexANN.dimAt (j + 1)),
          dagger |exactBiasUpdate counterexANN squareLoss (M := 1)
            (fun _ _ ↦ 0) (fun _ ↦ 0) (j + 1) k|) = 1 := by
      refine (Fintype.sum_equiv (finCongr hlen1) _ (fun j : Fin 1 ↦
        ∑ k : Fin (counterexANN.dimAt (j.val + 1)), dagger |exactBiasUpdate counterexANN squareLoss
          (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0) (j.val + 1) k|) fun _ ↦ rfl).trans ?_
      rw [Fin.sum_univ_one]
      have hterm : ∀ k : Fin (counterexANN.dimAt 1), dagger |exactBiasUpdate counterexANN squareLoss
          (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0) 1 k| = 1 / 3 := fun k ↦ by
        rw [counterexANN_exactBiasUpdate k, dagger_abs]; norm_num
      change (∑ k : Fin (counterexANN.dimAt 1), dagger |exactBiasUpdate counterexANN squareLoss
        (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0) 1 k|) = 1
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_fin, dimAt_counterexANN_one, nsmul_eq_mul]; norm_num
    rw [hsum_eq, sum_dims_counterexANN]; norm_num
  · intro j k h0; exfalso; fin_cases j
    have h3 := counterexANN_exactBiasUpdate k
    change exactBiasUpdate counterexANN squareLoss (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0) 1 k = 0 at h0
    linarith

/-- Every single-step noise realization `ω` satisfies `AssumptionB` on `counterexANN`. -/
theorem counterexANN_assumptionB (ω : StepSampleSpace counterexANN) :
    AssumptionB counterexANN squareLoss (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0) 1000
      (fun _ ↦ 1) counterexDom (stepBiasNoise ω) (stepWeightNoise ω) := by
  intro j k; fin_cases j
  set Φ' := gdUpdateStep counterexANN squareLoss (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0)
    1000 (fun _ ↦ 1) (stepBiasNoise ω) (stepWeightNoise ω)
  have hweight : ∀ r c, (Φ'.layerAt 0).weight r c = -1 := fun r c ↦ by
    rw [layerAt_gdUpdateStep _ _ _ _ _ _ _ _ 0 (by decide), AffineLayer.weight_cast]
    rw [gdUpdateLayer_def]; simp only [Matrix.of_apply]
    rw [counterexANN_exactWeightUpdate, mul_zero, sub_zero]; rfl
  let idx : Fin (Φ'.dimAt (0 + 1)) := k.cast (dimAt_gdUpdateStep _ _ _ _ _ _ _ _ (0 + 1)).symm
  let xIn (x : EuclideanSpace ℝ (Fin 1)) : Fin Φ'.inDim → ℝ :=
    castVec (inDim_gdUpdateStep _ _ _ _ _ _ _ _)
      (fun i : Fin counterexANN.inDim ↦ x.ofLp (i.cast inDim_counterexANN))
  have hfn : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      preact Φ' (0 + 1) le_rfl Φ'.one_le_length (xIn x) idx) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ -x.ofLp 0 + (Φ'.layerAt 0).bias idx := by
    ext x
    have hpre : preact Φ' (0 + 1) le_rfl Φ'.one_le_length (xIn x) idx =
        (Φ'.layerAt 0).eval (fun c : Fin (Φ'.dimAt 0) ↦ (xIn x) (c.cast Φ'.dimAt_zero)) idx :=
      congrFun (preact_one Φ' (xIn x)) idx
    have heval := AffineLayer.eval_apply (Φ'.layerAt 0)
      (fun c : Fin (Φ'.dimAt 0) ↦ (xIn x) (c.cast Φ'.dimAt_zero)) idx
    change preact Φ' (0 + 1) le_rfl Φ'.one_le_length (xIn x) idx = _
    rw [hpre, heval]
    have hdim0 : Φ'.dimAt 0 = 1 :=
      Φ'.dimAt_zero.symm.trans ((inDim_gdUpdateStep _ _ _ _ _ _ _ _).trans inDim_counterexANN)
    refine congrArg (· + (Φ'.layerAt 0).bias idx) ?_
    refine (Fintype.sum_equiv (finCongr hdim0) _ (fun c : Fin 1 ↦
      (Φ'.layerAt 0).weight idx (c.cast hdim0.symm) *
        (xIn x) ((c.cast hdim0.symm).cast Φ'.dimAt_zero)) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_one]; simp only [xIn, castVec_apply, hweight, neg_one_mul]; rfl
  change LipschitzOnWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
    preact Φ' (0 + 1) le_rfl Φ'.one_le_length (xIn x) idx) counterexDom
  rw [hfn]
  refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hsub : (-x.ofLp 0 + (Φ'.layerAt 0).bias idx) - (-y.ofLp 0 + (Φ'.layerAt 0).bias idx) =
      (y - x).ofLp 0 := by simp only [PiLp.sub_apply]; ring
  rw [hsub, ← Real.norm_eq_abs, dist_comm, dist_eq_norm]; exact PiLp.norm_apply_le (y - x) 0

private noncomputable def pieceInterval : Fin 4 → Set ℝ :=
  ![Set.Ioo 0 (1 / 4), Set.Ioo (1 / 4) (1 / 2), Set.Ioo (1 / 2) (3 / 4), Set.Ioo (3 / 4) 1]

private noncomputable def pieceMid : Fin 4 → ℝ := ![1 / 8, 3 / 8, 5 / 8, 7 / 8]
private noncomputable def pieceSlope : Fin 4 → ℝ := ![-3, -2, -1, 0]
private noncomputable def pieceIntercept : Fin 4 → ℝ := ![3 / 2, 5 / 4, 3 / 4, 0]

private lemma pieceMid_mem (r : Fin 4) : pieceMid r ∈ pieceInterval r := by
  fin_cases r <;> simp [pieceMid, pieceInterval] <;> norm_num

private lemma isOpen_pieceInterval (r : Fin 4) : IsOpen (pieceInterval r) := by
  fin_cases r <;> exact isOpen_Ioo

private lemma pieceInterval_subset_Icc (r : Fin 4) : pieceInterval r ⊆ Set.Icc (0 : ℝ) 1 := by
  fin_cases r <;> exact fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma counterex_piece_formula (r : Fin 4) {t : ℝ} (ht : t ∈ pieceInterval r) :
    (counterexANN.realize relu ∘ counterexSeg.coordAffineMap) t
        ((0 : Fin 1).cast outDim_counterexANN.symm) =
      pieceSlope r * t + pieceIntercept r := by
  change counterexANN.realize relu
    (fun i : Fin counterexANN.inDim ↦ counterexSeg.coordAffineMap t (i.cast inDim_counterexANN))
    ((0 : Fin 1).cast outDim_counterexANN.symm) = _
  rw [counterexANN_realize_apply]
  have hcoord : ∀ i : Fin counterexANN.inDim,
      counterexSeg.coordAffineMap t (i.cast inDim_counterexANN) = t := fun i ↦ by
    rw [show i.cast inDim_counterexANN = 0 from Fin.ext (Nat.lt_one_iff.mp i.isLt),
      counterexSeg_coordAffineMap]
  rw [hcoord ((0 : Fin 1).cast inDim_counterexANN.symm)]
  fin_cases r
  · rw [relu_eq_self_of_nonneg (by linarith [ht.1, ht.2]),
      relu_eq_self_of_nonneg (by linarith [ht.1, ht.2]),
      relu_eq_self_of_nonneg (by linarith [ht.1, ht.2])]; simp [pieceSlope, pieceIntercept]; ring
  · rw [relu_eq_zero_of_nonpos (by linarith [ht.1, ht.2]),
      relu_eq_self_of_nonneg (by linarith [ht.1, ht.2]),
      relu_eq_self_of_nonneg (by linarith [ht.1, ht.2])]; simp [pieceSlope, pieceIntercept]; ring
  · rw [relu_eq_zero_of_nonpos (by linarith [ht.1, ht.2]),
      relu_eq_zero_of_nonpos (by linarith [ht.1, ht.2]),
      relu_eq_self_of_nonneg (by linarith [ht.1, ht.2])]; simp [pieceSlope, pieceIntercept]; ring
  · rw [relu_eq_zero_of_nonpos (by linarith [ht.1, ht.2]),
      relu_eq_zero_of_nonpos (by linarith [ht.1, ht.2]),
      relu_eq_zero_of_nonpos (by linarith [ht.1, ht.2])]; simp [pieceSlope, pieceIntercept]

private lemma affineMap_sub_apply {n : ℕ} (A : ℝ →ᵃ[ℝ] (Fin n → ℝ)) (i : Fin n) (u v : ℝ) :
    A u i - A v i = (u - v) * A.linear 1 i := by
  have h : ∀ t, A t = t • A.linear 1 + A 0 := fun t ↦ eq_add_of_sub_eq <| by
    rw [← vsub_eq_sub, ← AffineMap.linear_apply_vsub, vsub_eq_sub, sub_zero]
    simpa using map_smul A.linear t (1 : ℝ)
  have hu := congrFun (h u) i; have hv := congrFun (h v) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv; linarith

/-- Along `counterexSeg`, `counterexANN.realize relu` has at least `4` affine pieces on `[0, 1]`. -/
theorem counterexANN_pieceCount_ge_four :
    4 ≤ affinePieceCount (counterexANN.realize relu ∘ counterexSeg.coordAffineMap)
      (Set.Icc 0 counterexSeg.len) := by
  let f := counterexANN.realize relu ∘ counterexSeg.coordAffineMap
  let o : Fin counterexANN.outDim := (0 : Fin 1).cast outDim_counterexANN.symm
  let Γ : ℝ →ᵃ[ℝ] (Fin counterexANN.inDim → ℝ) :=
    { toFun := fun t i ↦ counterexSeg.coordAffineMap t (i.cast inDim_counterexANN)
      linear :=
        { toFun := fun t i ↦ counterexSeg.coordAffineMap.linear t (i.cast inDim_counterexANN)
          map_add' := fun a b ↦ by
            ext i; exact congrFun (counterexSeg.coordAffineMap.linear.map_add a b) _
          map_smul' := fun c a ↦ by
            ext i; exact congrFun (counterexSeg.coordAffineMap.linear.map_smul c a) _ }
      map_vadd' := fun v t ↦ by ext i; exact congrFun (counterexSeg.coordAffineMap.map_vadd v t) _ }
  have hpwa : IsPiecewiseAffineOn f (Set.Icc 0 counterexSeg.len) := by
    change IsPiecewiseAffineOn (counterexANN.realize relu ∘ Γ) (Set.Icc 0 counterexSeg.len)
    refine ANN.isPiecewiseAffineOn_realize_relu_comp_affine counterexANN Γ
      (fun k _ hk2 ↦ ?_) Set.ordConnected_Icc
    rw [length_counterexANN] at hk2; have hk : k = 1 := by omega
    subst hk; decide
  rw [le_affinePieceCount_iff hpwa]; intro P hP; rw [isAffineCover_iff] at hP
  rcases hP with ⟨V, hVopen, hVcov, hVaff⟩
  choose idx hidx using fun r : Fin 4 ↦
    Set.mem_iUnion.mp (hVcov (pieceInterval_subset_Icc r (pieceMid_mem r)))
  have hpairs : ∀ r : Fin 4, ∃ u v : ℝ,
      u ∈ pieceInterval r ∩ V (idx r) ∧ v ∈ pieceInterval r ∩ V (idx r) ∧ u ≠ v := by
    intro r
    obtain ⟨u, huI, huV⟩ := mem_closure_iff_nhds.mp (hidx r) (pieceInterval r)
      ((isOpen_pieceInterval r).mem_nhds (pieceMid_mem r))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      ((isOpen_pieceInterval r).inter (hVopen (idx r))) u ⟨huI, huV.2⟩
    refine ⟨u, u + δ / 2, ⟨huI, huV.2⟩, hball ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  choose u v hu hv huv using hpairs
  have hinj : Function.Injective idx := by
    intro r s hrs; obtain ⟨A, hA⟩ := (isAffineOn_iff).mp (hVaff (idx r))
    have hslope : ∀ q : Fin 4, idx q = idx r → pieceSlope q = A.linear 1 o := fun q hq ↦ by
      have hu_mem : u q ∈ Set.Icc 0 counterexSeg.len ∩ V (idx r) :=
        hq ▸ ⟨counterexSeg_len ▸ pieceInterval_subset_Icc q (hu q).1, (hu q).2⟩
      have hv_mem : v q ∈ Set.Icc 0 counterexSeg.len ∩ V (idx r) :=
        hq ▸ ⟨counterexSeg_len ▸ pieceInterval_subset_Icc q (hv q).1, (hv q).2⟩
      have hsub : (u q - v q) * pieceSlope q = (u q - v q) * A.linear 1 o :=
        calc (u q - v q) * pieceSlope q
            = (pieceSlope q * u q + pieceIntercept q) -
                (pieceSlope q * v q + pieceIntercept q) := by ring
          _ = f (u q) o - f (v q) o := by
                rw [← counterex_piece_formula q (hu q).1, ← counterex_piece_formula q (hv q).1]
          _ = A (u q) o - A (v q) o := by rw [hA hu_mem, hA hv_mem]
          _ = (u q - v q) * A.linear 1 o := affineMap_sub_apply A o (u q) (v q)
      exact mul_left_cancel₀ (sub_ne_zero.mpr (huv q)) hsub
    have hslope_eq : pieceSlope r = pieceSlope s := (hslope r rfl).trans (hslope s hrs.symm).symm
    fin_cases r <;> fin_cases s <;> simp only [pieceSlope] at hslope_eq <;>
      first | rfl | norm_num at hslope_eq
  simpa using Fintype.card_le_of_injective idx hinj

private lemma mem_closure_pieceInterval (r : Fin 4) {a b t : ℝ} (hab : a < b)
    (hpi : pieceInterval r = Set.Ioo a b) (ha : a ≤ t) (hb : t ≤ b) :
    t ∈ ⋃ i : Fin 4, closure (Set.Icc (0 : ℝ) 1 ∩ pieceInterval i) := by
  refine Set.mem_iUnion.mpr ⟨r, ?_⟩
  rw [Set.inter_eq_right.mpr (pieceInterval_subset_Icc r), hpi, closure_Ioo hab.ne]; exact ⟨ha, hb⟩

/-- Along `counterexSeg`, `counterexANN.realize relu` has exact affine piece count `4`. -/
theorem counterexANN_pieceCount_eq_four :
    affinePieceCount (counterexANN.realize relu ∘ counterexSeg.coordAffineMap)
      (Set.Icc 0 counterexSeg.len) = 4 := by
  apply le_antisymm _ counterexANN_pieceCount_ge_four
  refine affinePieceCount_le ?_; rw [isAffineCover_iff]
  refine ⟨pieceInterval, isOpen_pieceInterval, fun t ht ↦ ?_, fun r ↦ ?_⟩
  · rw [counterexSeg_len] at ht ⊢
    rcases lt_trichotomy t (1 / 4) with h14 | rfl | h14
    · exact mem_closure_pieceInterval 0 (by norm_num) rfl ht.1 h14.le
    · exact mem_closure_pieceInterval 0 (by norm_num) rfl (by norm_num) (by norm_num)
    · rcases lt_trichotomy t (1 / 2) with h12 | rfl | h12
      · exact mem_closure_pieceInterval 1 (by norm_num) rfl h14.le h12.le
      · exact mem_closure_pieceInterval 1 (by norm_num) rfl (by norm_num) (by norm_num)
      · rcases lt_trichotomy t (3 / 4) with h34 | rfl | h34
        · exact mem_closure_pieceInterval 2 (by norm_num) rfl h12.le h34.le
        · exact mem_closure_pieceInterval 2 (by norm_num) rfl (by norm_num) (by norm_num)
        · exact mem_closure_pieceInterval 3 (by norm_num) rfl h34.le ht.2
  · rw [isAffineOn_iff]
    refine ⟨{ toFun := fun t _ ↦ pieceSlope r * t + pieceIntercept r
              linear :=
                { toFun := fun t _ ↦ pieceSlope r * t
                  map_add' := fun a b ↦ by ext; simp only [Pi.add_apply]; ring
                  map_smul' := fun c a ↦ by
                    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
              map_vadd' := fun v t ↦ by
                ext; simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring },
      fun t ht ↦ ?_⟩
    ext i; rw [show i = (0 : Fin 1).cast outDim_counterexANN.symm from
      Fin.ext (Nat.lt_one_iff.mp i.isLt)]
    exact counterex_piece_formula r ht.2

private lemma log_five_lt_two : Real.log 5 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hhalf : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
  have hpow : (3 / 2 : ℝ) ^ 4 < (Real.exp (1 / 2)) ^ 4 := by gcongr
  have hfive : (5 : ℝ) < (Real.exp (1 / 2)) ^ 4 := by
    linarith [show (5 : ℝ) < (3 / 2 : ℝ) ^ 4 by norm_num]
  rwa [← Real.exp_nat_mul, show (4 : ℕ) * (1 / 2 : ℝ) = 2 by norm_num] at hfive

private lemma counterexDom_nontrivial : counterexDom.Nontrivial := by
  refine ⟨0, by rw [mem_counterexDom_iff]; simp,
    counterexSeg.eval 1, counterexSeg_set_subset ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, fun h0 ↦ ?_⟩
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
  simp only [PiLp.zero_apply, LineSegment.eval_def, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hcoord
  have hbase : counterexSeg.base.ofLp 0 = 0 := rfl
  have hdir : counterexSeg.dir.ofLp 0 = 1 := by simp [counterexSeg]
  linarith

private lemma counterex_X_mem_dom :
    ∀ i : Fin 1, (WithLp.equiv 2 (Fin 1 → ℝ)).symm ((fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ)) i) ∈
      counterexDom := fun i ↦ by rw [mem_counterexDom_iff]; simp

private lemma affinePieceCount_realizeAt_eq {Φ Ψ : ANN} (h : Φ = Ψ)
    (hin : Φ.inDim = Ψ.inDim) (γ : LineSegment Ψ.inDim) :
    affinePieceCount (Φ.realizeAt relu hin rfl ∘ γ.coordAffineMap) (Set.Icc 0 γ.len) =
    affinePieceCount (Ψ.realize relu ∘ γ.coordAffineMap) (Set.Icc 0 γ.len) := by subst h; rfl

/-- Literal prefix minimum `ε̂_{j'} = min { ε_l | l : Fin L, l.1 + 1 ≤ j' }` (`theory.tex:84`),
returning `0` when the prefix is empty. -/
noncomputable def literalMinPrefixEps {L : ℕ} (eps : Fin L → ℝ) (j' : ℕ) : ℝ :=
  if h : (Finset.univ.filter fun l : Fin L ↦ l.1 + 1 ≤ j').Nonempty then
    (Finset.univ.filter fun l : Fin L ↦ l.1 + 1 ≤ j').inf' h eps
  else 0

lemma literalMinPrefixEps_def {L : ℕ} (eps : Fin L → ℝ) (j' : ℕ) :
    literalMinPrefixEps eps j' =
      if h : (Finset.univ.filter fun l : Fin L ↦ l.1 + 1 ≤ j').Nonempty then
        (Finset.univ.filter fun l : Fin L ↦ l.1 + 1 ≤ j').inf' h eps
      else 0 := by
  unfold literalMinPrefixEps; rfl

lemma literalMinPrefixEps_const_one {L j' : ℕ} (hL : 0 < L) (hj' : 1 ≤ j') :
    literalMinPrefixEps (fun _ : Fin L ↦ (1 : ℝ)) j' = 1 := by
  have hne : (Finset.univ.filter fun l : Fin L ↦ l.1 + 1 ≤ j').Nonempty :=
    ⟨⟨0, hL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩⟩
  rw [literalMinPrefixEps_def]
  split_ifs
  exact le_antisymm (Finset.inf'_le _ hne.choose_spec)
    ((Finset.le_inf'_iff hne _).mpr fun _ _ ↦ le_rfl)

/-- Literal Theorem 3.6 bound (`\label{thm:numberofpiecesinfulliteration}`, `theory.tex:115–119`):
`min_{1 ≤ j' ≤ Φ.length} (1 + (2 * c₀ / lam) * γ.len * j' * ε̂_{j'}⁻¹ * N^ν * log N) *`
`(2 * N)^(Φ.length - j')` with `ε̂_{j'} = literalMinPrefixEps eps j'` and `N = Φ.dims.sum`. -/
noncomputable def literalGoldenBound (Φ : ANN) (γ : LineSegment Φ.inDim) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (ν c₀ : ℝ) : ℝ :=
  (Finset.Icc 1 Φ.length).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Φ.one_le_length⟩⟩
    fun j' ↦
      (1 + (2 * c₀ / lam) * γ.len * (j' : ℝ) * (literalMinPrefixEps eps j')⁻¹ *
        (Φ.dims.sum : ℝ) ^ ν * Real.log (Φ.dims.sum : ℝ)) *
      (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j')

lemma literalGoldenBound_def (Φ : ANN) (γ : LineSegment Φ.inDim) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (ν c₀ : ℝ) :
    literalGoldenBound Φ γ lam eps ν c₀ =
      (Finset.Icc 1 Φ.length).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Φ.one_le_length⟩⟩
        fun j' ↦
          (1 + (2 * c₀ / lam) * γ.len * (j' : ℝ) * (literalMinPrefixEps eps j')⁻¹ *
            (Φ.dims.sum : ℝ) ^ ν * Real.log (Φ.dims.sum : ℝ)) *
          (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j') := by
  unfold literalGoldenBound; rfl

lemma literalGoldenBound_le (Φ : ANN) (γ : LineSegment Φ.inDim) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (ν c₀ : ℝ) {j' : ℕ} (hj1 : 1 ≤ j') (hj2 : j' ≤ Φ.length) :
    literalGoldenBound Φ γ lam eps ν c₀ ≤
      (1 + (2 * c₀ / lam) * γ.len * (j' : ℝ) * (literalMinPrefixEps eps j')⁻¹ *
        (Φ.dims.sum : ℝ) ^ ν * Real.log (Φ.dims.sum : ℝ)) *
      (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j') := by
  rw [literalGoldenBound_def]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)

/-- Literal Theorem 3.6 (`\label{thm:numberofpiecesinfulliteration}`, `theory.tex:107–122`) fails
at the deterministic initialization index `n = 1`: `counterexANN` (`dims = [1, 3, 1]`,
`dims.sum = 5`) satisfies Assumptions A and B at step `1` for every perturbation sample `ω` with
`lamSeq 1 = 1000`, `eps = 1`, `ν = 1`, `c₀ = 1`, yet `gdTrainSeq ... 1 = counterexANN` has `4`
affine pieces along `counterexSeg` whereas `2 * literalGoldenBound ... < 4` (witnessed at
`j' = 2`), so the exceedance event has probability `1 > 1/2`. -/
theorem erratum_thm_full_iteration_index_false :
    ∃ (Φ : ANN) (X : Fin 1 → Fin Φ.inDim → ℝ) (Y : Fin 1 → ℝ)
      (Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim))) (γ : LineSegment Φ.inDim)
      (lamSeq : ℕ → ℝ) (eps : Fin Φ.length → ℝ) (ν c₀ : ℝ),
      Φ.HasPosDims ∧ Φ.inDim = 1 ∧ Φ.outDim = 1 ∧ Φ.length = 2 ∧ Φ.dims.sum = 5 ∧
      Dom ⊆ {x | ∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 1} ∧ γ.set ⊆ Dom ∧ γ.len = 1 ∧
      (∀ i, (WithLp.equiv 2 (Fin Φ.inDim → ℝ)).symm (X i) ∈ Dom) ∧
      0 < ν ∧ 0 < c₀ ∧ (∀ n, 0 < lamSeq n) ∧ (∀ l, 0 < eps l) ∧
      (∀ k : Fin (Φ.dimAt 1), exactBiasUpdate Φ squareLoss X Y 1 k = 3) ∧
      (∀ (k : Fin (Φ.dimAt 1)) (m : Fin (Φ.dimAt 0)),
        exactWeightUpdate Φ squareLoss X Y 1 k m = 0) ∧
      (∀ ω : StepSampleSpace Φ,
        AssumptionA Φ squareLoss X Y (lamSeq 1) eps Dom ν c₀
          (stepBiasNoise ω) (stepWeightNoise ω)) ∧
      (∀ ω : StepSampleSpace Φ,
        AssumptionB Φ squareLoss X Y (lamSeq 1) eps Dom
          (stepBiasNoise ω) (stepWeightNoise ω)) ∧
      4 ≤ affinePieceCount (Φ.realize relu ∘ γ.coordAffineMap) (Set.Icc 0 γ.len) ∧
      2 * literalGoldenBound Φ γ (lamSeq 1) eps ν c₀ < 4 ∧
      fullMeasure Φ {ω : FullSampleSpace Φ |
        2 * literalGoldenBound Φ γ (lamSeq 1) eps ν c₀ ≤
        (affinePieceCount ((gdTrainSeq Φ squareLoss X Y lamSeq eps (fun n ↦ stepBiasNoise (ω n))
          (fun n ↦ stepWeightNoise (ω n)) 1).realizeAt relu (inDim_gdTrainSeq Φ squareLoss X Y
          lamSeq eps (fun n ↦ stepBiasNoise (ω n)) (fun n ↦ stepWeightNoise (ω n)) 1) rfl ∘
          γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)} = 1 ∧
      (1 / 2 : ENNReal) < fullMeasure Φ {ω : FullSampleSpace Φ |
        2 * literalGoldenBound Φ γ (lamSeq 1) eps ν c₀ ≤
        (affinePieceCount ((gdTrainSeq Φ squareLoss X Y lamSeq eps (fun n ↦ stepBiasNoise (ω n))
          (fun n ↦ stepWeightNoise (ω n)) 1).realizeAt relu (inDim_gdTrainSeq Φ squareLoss X Y
          lamSeq eps (fun n ↦ stepBiasNoise (ω n)) (fun n ↦ stepWeightNoise (ω n)) 1) rfl ∘
          γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)} := by
  have heps2 : literalMinPrefixEps (fun _ : Fin counterexANN.length ↦ (1 : ℝ)) 2 = 1 :=
    literalMinPrefixEps_const_one counterexANN.length_pos (by omega)
  have hle_two : literalGoldenBound counterexANN counterexSeg 1000 (fun _ ↦ 1) 1 1 ≤
      (1 + (2 * (1 : ℝ) / 1000) * counterexSeg.len * (2 : ℝ) *
        (literalMinPrefixEps (fun _ : Fin counterexANN.length ↦ (1 : ℝ)) 2)⁻¹ *
        (counterexANN.dims.sum : ℝ) ^ (1 : ℝ) * Real.log (counterexANN.dims.sum : ℝ)) *
      (2 * (counterexANN.dims.sum : ℝ)) ^ (counterexANN.length - 2) :=
    literalGoldenBound_le counterexANN counterexSeg 1000 (fun _ ↦ 1) 1 1
      (by decide) (by rw [length_counterexANN])
  have hval_lt : 2 * ((1 + (2 * (1 : ℝ) / 1000) * counterexSeg.len * (2 : ℝ) *
      (literalMinPrefixEps (fun _ : Fin counterexANN.length ↦ (1 : ℝ)) 2)⁻¹ *
      (counterexANN.dims.sum : ℝ) ^ (1 : ℝ) * Real.log (counterexANN.dims.sum : ℝ)) *
      (2 * (counterexANN.dims.sum : ℝ)) ^ (counterexANN.length - 2)) < 4 := by
    rw [heps2]
    simp only [counterexSeg_len, length_counterexANN, sum_dims_counterexANN, Nat.sub_self,
      pow_zero, mul_one]
    have hlog := log_five_lt_two
    norm_num
    linarith
  have hbound : 2 * literalGoldenBound counterexANN counterexSeg 1000 (fun _ ↦ 1) 1 1 < 4 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle_two (by norm_num)) hval_lt
  refine ⟨counterexANN, fun _ _ ↦ 0, fun _ ↦ 0, counterexDom, counterexSeg,
    fun _ ↦ 1000, fun _ ↦ 1, 1, 1,
    hasPosDims_counterexANN, inDim_counterexANN, outDim_counterexANN,
    length_counterexANN, sum_dims_counterexANN, ?_, counterexSeg_set_subset,
    counterexSeg_len, counterex_X_mem_dom, zero_lt_one, zero_lt_one, fun _ ↦ by norm_num,
    fun _ ↦ zero_lt_one, counterexANN_exactBiasUpdate, counterexANN_exactWeightUpdate,
    counterexANN_assumptionA, counterexANN_assumptionB, counterexANN_pieceCount_ge_four,
    hbound, ?_⟩
  · intro x hx i; fin_cases i; exact (mem_counterexDom_iff x).mp hx
  · have hge4 : (4 : ℝ) ≤ (affinePieceCount (counterexANN.realize relu ∘
        counterexSeg.coordAffineMap) (Set.Icc 0 counterexSeg.len) : ℝ) := by
      exact_mod_cast counterexANN_pieceCount_ge_four
    have huniv : {ω : FullSampleSpace counterexANN |
        2 * literalGoldenBound counterexANN counterexSeg 1000 (fun _ ↦ 1) 1 1 ≤
        (affinePieceCount ((gdTrainSeq counterexANN squareLoss (M := 1)
          (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1000) (fun _ ↦ 1)
          (fun n ↦ stepBiasNoise (ω n)) (fun n ↦ stepWeightNoise (ω n)) 1).realizeAt relu
          (inDim_gdTrainSeq counterexANN squareLoss (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0)
            (fun _ ↦ 1000) (fun _ ↦ 1) (fun n ↦ stepBiasNoise (ω n))
            (fun n ↦ stepWeightNoise (ω n)) 1) rfl ∘
          counterexSeg.coordAffineMap) (Set.Icc 0 counterexSeg.len) : ℝ)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hpc : affinePieceCount ((gdTrainSeq counterexANN squareLoss (M := 1)
          (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1000) (fun _ ↦ 1)
          (fun n ↦ stepBiasNoise (ω n)) (fun n ↦ stepWeightNoise (ω n)) 1).realizeAt relu
          (inDim_gdTrainSeq counterexANN squareLoss (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0)
            (fun _ ↦ 1000) (fun _ ↦ 1) (fun n ↦ stepBiasNoise (ω n))
            (fun n ↦ stepWeightNoise (ω n)) 1) rfl ∘
          counterexSeg.coordAffineMap) (Set.Icc 0 counterexSeg.len) =
          affinePieceCount (counterexANN.realize relu ∘ counterexSeg.coordAffineMap)
            (Set.Icc 0 counterexSeg.len) :=
        affinePieceCount_realizeAt_eq (gdTrainSeq_one counterexANN squareLoss (M := 1)
          (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1000) (fun _ ↦ 1)
          (fun n ↦ stepBiasNoise (ω n)) (fun n ↦ stepWeightNoise (ω n)))
          (inDim_gdTrainSeq counterexANN squareLoss (M := 1) (fun _ _ ↦ 0) (fun _ ↦ 0)
            (fun _ ↦ 1000) (fun _ ↦ 1) (fun n ↦ stepBiasNoise (ω n))
            (fun n ↦ stepWeightNoise (ω n)) 1) counterexSeg
      rw [hpc]; linarith
    have hprob : fullMeasure counterexANN _ = 1 :=
      (congrArg (fullMeasure counterexANN) huniv).trans measure_univ
    exact ⟨hprob, lt_of_lt_of_eq (by norm_num) hprob.symm⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `AssumptionA` and `AssumptionB`
with `L = 2`, `N = 5`, `Dom.Nontrivial`, `γ.len = 1`, nonzero exact bias updates (`= 3`), and
`affinePieceCount = 4`. -/
theorem gd_hypotheses_joint_witness :
    ∃ (Φ : ANN) (X : Fin 1 → Fin Φ.inDim → ℝ) (Y : Fin 1 → ℝ)
      (Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim))) (γ : LineSegment Φ.inDim)
      (lam : ℝ) (eps : Fin Φ.length → ℝ) (ν c₀ : ℝ),
      Φ.HasPosDims ∧ Φ.inDim = 1 ∧ Φ.outDim = 1 ∧ Φ.length = 2 ∧ Φ.dims.sum = 5 ∧
      Dom.Nontrivial ∧ Dom ⊆ {x | ∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 1} ∧
      γ.set ⊆ Dom ∧ γ.len = 1 ∧
      (∀ i, (WithLp.equiv 2 (Fin Φ.inDim → ℝ)).symm (X i) ∈ Dom) ∧
      0 < lam ∧ (∀ l, 0 < eps l) ∧ 0 < ν ∧ 0 < c₀ ∧
      (∀ k : Fin (Φ.dimAt 1), exactBiasUpdate Φ squareLoss X Y 1 k ≠ 0) ∧
      (∀ ω : StepSampleSpace Φ,
        AssumptionA Φ squareLoss X Y lam eps Dom ν c₀ (stepBiasNoise ω) (stepWeightNoise ω)) ∧
      (∀ ω : StepSampleSpace Φ,
        AssumptionB Φ squareLoss X Y lam eps Dom (stepBiasNoise ω) (stepWeightNoise ω)) ∧
      affinePieceCount (Φ.realize relu ∘ γ.coordAffineMap) (Set.Icc 0 γ.len) = 4 := by
  refine ⟨counterexANN, fun _ _ ↦ 0, fun _ ↦ 0, counterexDom, counterexSeg,
    1000, fun _ ↦ 1, 1, 1,
    hasPosDims_counterexANN, inDim_counterexANN, outDim_counterexANN,
    length_counterexANN, sum_dims_counterexANN, counterexDom_nontrivial, ?_,
    counterexSeg_set_subset, counterexSeg_len, counterex_X_mem_dom,
    by norm_num, fun _ ↦ zero_lt_one, zero_lt_one, zero_lt_one, ?_,
    counterexANN_assumptionA, counterexANN_assumptionB, counterexANN_pieceCount_eq_four⟩
  · intro x hx i; fin_cases i; exact (mem_counterexDom_iff x).mp hx
  · intro k; rw [counterexANN_exactBiasUpdate k]; norm_num

end ErratumThmFullIteration

end Papers.arxiv_2210_00805
