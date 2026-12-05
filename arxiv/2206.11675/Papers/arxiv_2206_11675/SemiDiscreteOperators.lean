module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11675.HilbertConvexOpt
public import Papers.arxiv_2206_11675.GalerkinMatrices
public import Papers.arxiv_2206_11675.NonlinearReaction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Semi-Discrete Differential Operators, Corollary 4.1, Theorem 4.1, and Cost Functional $J_\lambda$

This module formalizes the semi-discrete linear and nonlinear radiative-transport differential
operators on `SemiDiscreteH1` and `SemiDiscreteH10`, the normalized equations `(4.2)`--`(4.61)`,
Corollary 4.1 (`(4.62)`--`(4.63)`), Theorem 4.1 (the semi-discrete Carleman estimate `(4.8)` via
`(5.100)`--`(5.50)` together with an explicit counterexample to unit factor `1`), and the
Carleman-weighted least-squares cost functional `J_λ` (`(4.7)`) of `arXiv:2206.11675v1`, proved
under standard Lean axioms.

## Main declarations

* `rteMatrixMulL2`, `carlemanWeightL2_rteMatrixMulL2`,
  `norm_sq_rteMatrixMulL2_le_of_entry_bound`, `norm_sq_rteMatrixMulL2_ge_of_pointwise`:
  continuous matrix multipliers on `SemiDiscreteL2` commuting with `carlemanWeightL2`.
* `semiDiscreteH10ValueL`, `semiDiscreteH10DiffXL`, `semiDiscreteH10DerivYL`,
  `rteSemiDiscreteLinOp`, `rteSemiDiscreteLinOpH10`, `rteSemiDiscreteNormLinOp`,
  `rteSemiDiscreteNormLinOpH10`, `rteSemiDiscreteLinOpLit`, `rteSemiDiscreteNormLinOpLit`:
  linear and normalized linear transport operators on `SemiDiscreteH1` and `SemiDiscreteH10`.
* `semiDiscreteRepVec`, `rteNormalizedReaction`, `rteNormalizedReactionDeriv`,
  `rteNormalizedReactionRem`, `hasFDerivAt_rteNormalizedReaction`,
  `exists_rteNormalizedReaction_taylor_bounds`, `rteSemiDiscreteNonlinOp`,
  `rteSemiDiscreteNormNonlinOp`, `rteSemiDiscreteResidual`, `rteSemiDiscreteNormResidual`,
  `IsSemiDiscreteRTESolution`: normalized scattering reaction $\Phi^h$, Taylor bounds
  `(4.5)`--`(4.61)`, full semi-discrete PDE residual `(3.42)`, and solution predicate
  `(3.42)`--`(3.43)`.
* `corollary4_1_pointwise`, `corollary4_1_pointwise_inhomogeneous`, `corollary4_1_L2`,
  `corollary4_1_carlemanL2`, `corollary4_1_residual_carlemanL2`: Corollary 4.1 coercivity.
* `norm_sq_carlemanWeightL2_diffX_le_same_weight`, `norm_sq_carlemanWeightL2_sum_G_diffX_le`,
  `rteCarlemanThreshold`, `carleman_normLinOp_ge`, `carleman_normLinOp_toH1_ge`,
  `carleman_derivY_unit_factor_false`, `not_carleman_normLinOp_unit_factor`:
  Theorem 4.1 Carleman estimate with factor `1 / 4` on both terms, and explicit counterexamples
  showing unit constant `1` in `(4.8)` fails at `m = 2` (or when $G_i = 0$).
* `rteCostFunctional`, `rteCostFunctional_nonneg`, `rteCostFunctional_eq_zero_iff`,
  `rteCostFunctional_ge_normResidual`: weighted cost functional $J_\lambda(W^h)$ (`(4.7)`).

## Source correspondence

* `arXiv:2206.11675v1`, Section 3.4, `(3.42)`--`(3.45)`: `rteSemiDiscreteLinOp`,
  `rteSemiDiscreteNonlinOp`, `rteSemiDiscreteResidual`, `IsSemiDiscreteRTESolution`.
* `arXiv:2206.11675v1`, Section 4, `(4.2)`--`(4.7)`, Corollary 4.1 (`(4.62)`--`(4.63)`),
  Theorem 4.1 (`(4.8)`): `rteSemiDiscreteNormLinOp`, `rteNormalizedReaction`,
  `rteNormalizedReactionDeriv`, `rteNormalizedReactionRem`, `corollary4_1_pointwise`,
  `corollary4_1_residual_carlemanL2`, `carleman_normLinOp_ge`, `rteCostFunctional`.
* `arXiv:2206.11675v1`, Section 5.1, `(5.100)`--`(5.50)`:
  `norm_sq_carlemanWeightL2_diffX_le_same_weight`, `norm_sq_carlemanWeightL2_sum_G_diffX_le`,
  `norm_sq_carlemanWeightL2_normLinOp_ge_split`, `carleman_normLinOp_ge`.

## Formalization notes

* Statement discrepancy in `arXiv:2206.11675v1`, Section 4, Theorem 4.1 (`(4.8)`, `TRv4.tex:1305`):
  `(4.8)` prints constant `1` on the right-hand side (`‖W_y^h e^{λ y}‖² + λ² ‖W^h e^{λ y}‖²`),
  whereas combining `(5.3)` (`C_{3,1} < 1`, e.g. `2 / 3` from `(u + v)² ≥ (2 / 3) u² - 2 v²`)
  with `(5.50)` (`1 / 2`) yields factor `1 / 4` on both terms (`carleman_normLinOp_ge`). With
  constant `1`, `(4.8)` fails whenever `m = 2` (where centered horizontal differences vanish on
  `H_{N,0}^{1,h}`) or `G_i = 0`, for every nonzero `W^h ∈ H_{N,0}^{1,h}` and every `λ ≠ 0`
  (`not_carleman_normLinOp_unit_factor`, `carleman_derivY_unit_factor_false`).
* Statement note on Corollary 4.1 (`(4.63)`, `TRv4.tex:1275`) and `(5.2)` (`TRv4.tex:1548`):
  `(4.63)` omits `+ F^h(W^h, x^h)` on the left-hand side for `Y` from `(4.62)`, and `(5.2)`
  prints `‖W^h e^{λ y}‖` without the squared `L_N^{2,h}` norm; the corrected inequalities are
  proved in `corollary4_1_pointwise_inhomogeneous` and `norm_sq_carlemanWeightL2_sum_G_diffX_le`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set
open scoped Topology Interval InnerProductSpace ENNReal

namespace Papers.arxiv_2206_11675

open TauCeti

local instance instIsFiniteMeasureIooOp (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by simp⟩

/-! ### Section 1: Continuous Matrix Multipliers on `SemiDiscreteL2` -/

private lemma finset_sum_op_memLp {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun y ↦ ∑ i ∈ s, f i y) 2 μ := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun a s ha ih hf ↦ ?_
  have h := (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
  rwa [show (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + _ from funext fun y ↦ sum_insert ha]

private lemma finset_sum_op_integrable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun y ↦ ∑ i ∈ s, f i y) μ := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun a s ha ih hf ↦ ?_
  have h := (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
  rwa [show (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + _ from funext fun y ↦ sum_insert ha]

private lemma finset_sum_op_integral {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ y, (∑ i ∈ s, f i y) ∂μ = ∑ i ∈ s, ∫ y, f i y ∂μ := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun a s ha ih hf ↦ ?_
  have hf' : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (mem_insert_of_mem hi)
  simp_rw [sum_insert ha]
  rw [integral_add (hf a (mem_insert_self a s)) (finset_sum_op_integrable s hf'), ih hf']

private lemma continuousOn_toEuclideanLin_op {X : Type*} [TopologicalSpace X] {N : ℕ}
    {M : X → Matrix (Fin N) (Fin N) ℝ} {v : X → EuclideanSpace ℝ (Fin N)} {S : Set X}
    (hM : ContinuousOn M S) (hv : ContinuousOn v S) :
    ContinuousOn (fun x ↦ Matrix.toEuclideanLin (M x) (v x)) S := by
  have hcoord : ContinuousOn (fun x (k : Fin N) ↦ ∑ s : Fin N, M x k s * v x s) S :=
    continuousOn_pi' fun k ↦ continuousOn_finsetSum univ fun s _ ↦
      ((Continuous.matrix_elem continuous_id k s).comp_continuousOn hM).mul
        (((continuous_apply s).comp (PiLp.continuous_ofLp 2 (fun _ ↦ ℝ))).comp_continuousOn hv)
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp_continuousOn hcoord).congr fun x _ ↦ ?_
  apply PiLp.ext; intro k; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma exists_entry_bound_of_continuousOn {N n : ℕ} {A a b : ℝ}
    {M : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ}
    (hM : ContinuousOn M (rteClosedPrism n A a b)) :
    ∃ B ≥ 0, ∀ x ∈ rteClosedPrism n A a b, ∀ k s : Fin N, |M x k s| ≤ B := by
  have hentry : ∀ k s : Fin N, ∃ B : ℝ, ∀ x ∈ rteClosedPrism n A a b, |M x k s| ≤ B :=
    fun k s ↦ by
      simpa [Real.norm_eq_abs] using (isCompact_rteClosedPrism n A a b).exists_bound_of_continuousOn
        ((Continuous.matrix_elem continuous_id k s).comp_continuousOn hM)
  choose B hB using hentry
  refine ⟨∑ k : Fin N, ∑ s : Fin N, max 0 (B k s),
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ le_max_left 0 _, fun x hx k s ↦ ?_⟩
  exact (hB k s x hx).trans ((le_max_right 0 (B k s)).trans
    ((single_le_sum (fun s' _ ↦ le_max_left 0 (B k s')) (mem_univ s)).trans
      (single_le_sum (fun k' _ ↦ sum_nonneg fun s' _ ↦ le_max_left 0 (B k' s')) (mem_univ k))))

private lemma norm_toEuclideanLin_sq_le_entry {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {B : ℝ} (hM : ∀ k s, |M k s| ≤ B) (v : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanLin M v‖ ^ 2 ≤ ((N : ℝ) * B) ^ 2 * ‖v‖ ^ 2 := by
  have hv_sq : ∑ s : Fin N, (v s) ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hrow : ∀ k : Fin N, ((Matrix.toEuclideanLin M v) k) ^ 2 ≤ ((N : ℝ) * B ^ 2) * ‖v‖ ^ 2 :=
    fun k ↦ by
      have hval : (Matrix.toEuclideanLin M v) k = ∑ s : Fin N, M k s * v s := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hval, ← hv_sq]
      refine (sum_mul_sq_le_sq_mul_sq univ (fun s ↦ M k s) (fun s ↦ v s)).trans ?_
      gcongr
      calc ∑ s : Fin N, (M k s) ^ 2 ≤ ∑ _ : Fin N, B ^ 2 :=
            sum_le_sum fun s _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM k s) 2
        _ = (N : ℝ) * B ^ 2 := by simp
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ k : Fin N, ‖(Matrix.toEuclideanLin M v) k‖ ^ 2
        = ∑ k : Fin N, ((Matrix.toEuclideanLin M v) k) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _ : Fin N, ((N : ℝ) * B ^ 2) * ‖v‖ ^ 2 := sum_le_sum fun k _ ↦ hrow k
    _ = ((N : ℝ) * B) ^ 2 * ‖v‖ ^ 2 := by simp only [sum_const, card_fin, nsmul_eq_mul]; ring

private lemma memLp_matrixMul_row {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m) (hA : 0 ≤ A)
    {M : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ}
    (hM : ContinuousOn M (rteClosedPrism n A a b))
    (Q : SemiDiscreteL2 N n m a b) (j : InteriorGridIndex n m) (k : Fin N) :
    MemLp (fun y ↦ ∑ s : Fin N, M (rteGridPoint A (interiorToFullGrid hm j) y) k s * Q j s y)
      2 (volume.restrict (Ioo a b)) := by
  obtain ⟨B, hB_nn, hB⟩ := exists_entry_bound_of_continuousOn hM
  refine finset_sum_op_memLp univ fun s _ ↦ ?_
  have hc : ContinuousOn (fun y ↦ M (rteGridPoint A (interiorToFullGrid hm j) y) k s) (Icc a b) :=
    ((Continuous.matrix_elem continuous_id k s).comp_continuousOn hM).comp
      (continuous_rteGridPoint A (interiorToFullGrid hm j)).continuousOn
      fun _ hy ↦ rteGridPoint_mem_rteClosedPrism hA _ hy
  refine MemLp.of_le ((Lp.memLp (Q j s)).const_mul B)
    (((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      (Lp.aestronglyMeasurable (Q j s))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hB_nn]
  exact mul_le_mul_of_nonneg_right
    (hB _ (rteGridPoint_mem_rteClosedPrism hA _ (Ioo_subset_Icc_self hy)) k s) (abs_nonneg _)

private lemma norm_sq_matrixMul_le_of_entry_bound {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m)
    (hA : 0 ≤ A) {M : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ}
    (hM : ContinuousOn M (rteClosedPrism n A a b)) {B : ℝ}
    (hB : ∀ x ∈ rteClosedPrism n A a b, ∀ k s : Fin N, |M x k s| ≤ B)
    (Q : SemiDiscreteL2 N n m a b) :
    ‖(WithLp.toLp 2 fun j : InteriorGridIndex n m ↦ WithLp.toLp 2 fun k : Fin N ↦
        (memLp_matrixMul_row hm hA hM Q j k).toLp _ :
        SemiDiscreteL2 N n m a b)‖ ^ 2 ≤ ((N : ℝ) * B) ^ 2 * ‖Q‖ ^ 2 := by
  rw [norm_sq_eq_sum_integral, norm_sq_eq_sum_integral, Finset.mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hl : ∀ k : Fin N, Integrable (fun y ↦ ((memLp_matrixMul_row hm hA hM Q j k).toLp _ y) ^ 2)
      (volume.restrict (Ioo a b)) := fun k ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp ((memLp_matrixMul_row hm hA hM Q j k).toLp _)).integrable_sq
  have hr : ∀ s : Fin N, Integrable (fun y ↦ (Q j s y) ^ 2) (volume.restrict (Ioo a b)) :=
    fun s ↦ by simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (Q j s)).integrable_sq
  rw [← finset_sum_op_integral univ (fun k _ ↦ hl k),
    ← finset_sum_op_integral univ (fun s _ ↦ hr s), ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    ((finset_sum_op_integrable univ fun s _ ↦ hr s).const_mul _) ?_
  have hall : ∀ᵐ y ∂volume.restrict (Ioo a b), ∀ k : Fin N,
      ((memLp_matrixMul_row hm hA hM Q j k).toLp _ y) =
        ∑ s : Fin N, M (rteGridPoint A (interiorToFullGrid hm j) y) k s * Q j s y :=
    eventually_all.mpr fun k ↦ (memLp_matrixMul_row hm hA hM Q j k).coeFn_toLp
  filter_upwards [hall, ae_restrict_mem measurableSet_Ioo] with y hy hyI
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun s ↦ Q j s y
  let x := rteGridPoint A (interiorToFullGrid hm j) y
  have hnl : ∑ k : Fin N, ((memLp_matrixMul_row hm hA hM Q j k).toLp _ y) ^ 2 =
      ‖Matrix.toEuclideanLin (M x) v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; refine sum_congr rfl fun k _ ↦ ?_
    rw [hy k, Real.norm_eq_abs, sq_abs]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, v, x]
  have hnv : ‖v‖ ^ 2 = ∑ s : Fin N, (Q j s y) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs, v]
  rw [hnl, ← hnv]
  exact norm_toEuclideanLin_sq_le_entry (M x)
    (hB x (rteGridPoint_mem_rteClosedPrism hA _ (Ioo_subset_Icc_self hyI))) v

/-- Continuous pointwise matrix-vector multiplication `Q ↦ (y ↦ M(x_j(y)) *_v Q_j(y))` on
`SemiDiscreteL2 N n m a b` for any matrix field `M` continuous on `rteClosedPrism n A a b`. -/
def rteMatrixMulL2 {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m) (hA : 0 ≤ A)
    (M : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ)
    (hM : ContinuousOn M (rteClosedPrism n A a b)) :
    SemiDiscreteL2 N n m a b →L[ℝ] SemiDiscreteL2 N n m a b :=
  let hBex := exists_entry_bound_of_continuousOn hM
  LinearMap.mkContinuous
    { toFun := fun Q ↦ WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun k ↦
        (memLp_matrixMul_row hm hA hM Q j k).toLp _
      map_add' := fun Q₁ Q₂ ↦ by
        apply PiLp.ext; intro j; apply PiLp.ext; intro k; apply Lp.ext
        have hq : ∀ᵐ y ∂volume.restrict (Ioo a b), ∀ s : Fin N,
            ((Q₁ + Q₂) j s : ℝ → ℝ) y = Q₁ j s y + Q₂ j s y :=
          eventually_all.mpr fun s ↦ Lp.coeFn_add (Q₁ j s) (Q₂ j s)
        filter_upwards [(memLp_matrixMul_row hm hA hM (Q₁ + Q₂) j k).coeFn_toLp,
          Lp.coeFn_add ((memLp_matrixMul_row hm hA hM Q₁ j k).toLp _)
            ((memLp_matrixMul_row hm hA hM Q₂ j k).toLp _),
          (memLp_matrixMul_row hm hA hM Q₁ j k).coeFn_toLp,
          (memLp_matrixMul_row hm hA hM Q₂ j k).coeFn_toLp, hq] with y h12 hadd h1 h2 hqs
        change ((memLp_matrixMul_row hm hA hM (Q₁ + Q₂) j k).toLp _) y =
          ((memLp_matrixMul_row hm hA hM Q₁ j k).toLp _ +
            (memLp_matrixMul_row hm hA hM Q₂ j k).toLp _) y
        rw [h12, hadd, Pi.add_apply, h1, h2, ← sum_add_distrib]
        exact sum_congr rfl fun s _ ↦ by rw [hqs s, mul_add]
      map_smul' := fun c Q ↦ by
        apply PiLp.ext; intro j; apply PiLp.ext; intro k; apply Lp.ext
        have hq : ∀ᵐ y ∂volume.restrict (Ioo a b), ∀ s : Fin N,
            ((c • Q) j s : ℝ → ℝ) y = c * Q j s y :=
          eventually_all.mpr fun s ↦ Lp.coeFn_smul c (Q j s)
        filter_upwards [(memLp_matrixMul_row hm hA hM (c • Q) j k).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_matrixMul_row hm hA hM Q j k).toLp _),
          (memLp_matrixMul_row hm hA hM Q j k).coeFn_toLp, hq] with y hcq hsm h1 hqs
        change ((memLp_matrixMul_row hm hA hM (c • Q) j k).toLp _) y =
          (c • (memLp_matrixMul_row hm hA hM Q j k).toLp _) y
        have hsm' : (c • (memLp_matrixMul_row hm hA hM Q j k).toLp _) y =
            c * (memLp_matrixMul_row hm hA hM Q j k).toLp _ y := hsm
        rw [hcq, hsm', h1, Finset.mul_sum]
        exact sum_congr rfl fun s _ ↦ by rw [hqs s]; ring }
    ((N : ℝ) * hBex.choose) (fun Q ↦ by
      refine le_of_sq_le_sq ?_
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hBex.choose_spec.1) (norm_nonneg Q))
      rw [mul_pow]; exact norm_sq_matrixMul_le_of_entry_bound hm hA hM hBex.choose_spec.2 Q)

/-- Almost-everywhere evaluation of `rteMatrixMulL2`. -/
theorem rteMatrixMulL2_apply_ae {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m) (hA : 0 ≤ A)
    (M : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ)
    (hM : ContinuousOn M (rteClosedPrism n A a b))
    (Q : SemiDiscreteL2 N n m a b) (j : InteriorGridIndex n m) (k : Fin N) :
    (rteMatrixMulL2 hm hA M hM Q j k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun y ↦ ∑ s : Fin N, M (rteGridPoint A (interiorToFullGrid hm j) y) k s * Q j s y :=
  (memLp_matrixMul_row hm hA hM Q j k).coeFn_toLp

/-- Composition of continuous matrix multipliers on `SemiDiscreteL2` corresponds to pointwise matrix
multiplication. -/
theorem rteMatrixMulL2_mul {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m) (hA : 0 ≤ A)
    (M₁ M₂ : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ)
    (hM₁ : ContinuousOn M₁ (rteClosedPrism n A a b))
    (hM₂ : ContinuousOn M₂ (rteClosedPrism n A a b))
    (hM₁₂ : ContinuousOn (fun x ↦ M₁ x * M₂ x) (rteClosedPrism n A a b))
    (Q : SemiDiscreteL2 N n m a b) :
    rteMatrixMulL2 hm hA M₁ hM₁ (rteMatrixMulL2 hm hA M₂ hM₂ Q) =
      rteMatrixMulL2 hm hA (fun x ↦ M₁ x * M₂ x) hM₁₂ Q := by
  apply PiLp.ext; intro j; apply PiLp.ext; intro k; apply Lp.ext
  have hall : ∀ᵐ y ∂volume.restrict (Ioo a b), ∀ r : Fin N,
      (rteMatrixMulL2 hm hA M₂ hM₂ Q j r : ℝ → ℝ) y =
        ∑ s : Fin N, M₂ (rteGridPoint A (interiorToFullGrid hm j) y) r s * Q j s y :=
    eventually_all.mpr fun r ↦ rteMatrixMulL2_apply_ae hm hA M₂ hM₂ Q j r
  filter_upwards [rteMatrixMulL2_apply_ae hm hA M₁ hM₁ (rteMatrixMulL2 hm hA M₂ hM₂ Q) j k,
    rteMatrixMulL2_apply_ae hm hA (fun x ↦ M₁ x * M₂ x) hM₁₂ Q j k, hall] with y h1 h12 h2
  rw [h1, h12]
  calc ∑ r : Fin N, M₁ (rteGridPoint A (interiorToFullGrid hm j) y) k r *
          (rteMatrixMulL2 hm hA M₂ hM₂ Q j r : ℝ → ℝ) y
      = ∑ r : Fin N, ∑ s : Fin N, M₁ (rteGridPoint A (interiorToFullGrid hm j) y) k r *
          (M₂ (rteGridPoint A (interiorToFullGrid hm j) y) r s * Q j s y) :=
        sum_congr rfl fun r _ ↦ by rw [h2 r, Finset.mul_sum]
    _ = ∑ s : Fin N, ∑ r : Fin N, M₁ (rteGridPoint A (interiorToFullGrid hm j) y) k r *
          (M₂ (rteGridPoint A (interiorToFullGrid hm j) y) r s * Q j s y) := sum_comm
    _ = ∑ s : Fin N, (M₁ (rteGridPoint A (interiorToFullGrid hm j) y) *
          M₂ (rteGridPoint A (interiorToFullGrid hm j) y)) k s * Q j s y :=
        sum_congr rfl fun s _ ↦ by
          rw [Matrix.mul_apply, sum_mul]; exact sum_congr rfl fun r _ ↦ by ring

/-- Pointwise identity matrices on `rteClosedPrism n A a b` act as the identity on
`SemiDiscreteL2`. -/
theorem rteMatrixMulL2_eq_self_of_eq_one {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m) (hA : 0 ≤ A)
    {M : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ}
    (hM : ContinuousOn M (rteClosedPrism n A a b))
    (hone : ∀ x ∈ rteClosedPrism n A a b, M x = 1) (Q : SemiDiscreteL2 N n m a b) :
    rteMatrixMulL2 hm hA M hM Q = Q := by
  apply PiLp.ext; intro j; apply PiLp.ext; intro k; apply Lp.ext
  filter_upwards [rteMatrixMulL2_apply_ae hm hA M hM Q j k,
    ae_restrict_mem measurableSet_Ioo] with y hy hyI
  rw [hy, hone _ (rteGridPoint_mem_rteClosedPrism hA _ (Ioo_subset_Icc_self hyI))]
  simp [Matrix.one_apply]

/-- Cancellation of `D * D⁻¹` for pointwise invertible continuous matrix fields on
`rteClosedPrism n A a b`. -/
theorem rteMatrixMulL2_mul_inv_cancel {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m) (hA : 0 ≤ A)
    {D : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ}
    (hD : ContinuousOn D (rteClosedPrism n A a b))
    (hDinv : ContinuousOn (fun x ↦ (D x)⁻¹) (rteClosedPrism n A a b))
    (hUnit : ∀ x ∈ rteClosedPrism n A a b, IsUnit (D x)) (Q : SemiDiscreteL2 N n m a b) :
    rteMatrixMulL2 hm hA D hD (rteMatrixMulL2 hm hA (fun x ↦ (D x)⁻¹) hDinv Q) = Q := by
  have heq : ∀ x ∈ rteClosedPrism n A a b, D x * (D x)⁻¹ = 1 := fun x hx ↦
    Matrix.mul_nonsing_inv (D x) ((Matrix.isUnit_iff_isUnit_det (D x)).mp (hUnit x hx))
  have hp : ContinuousOn (fun x ↦ D x * (D x)⁻¹) (rteClosedPrism n A a b) :=
    (continuousOn_const (c := (1 : Matrix (Fin N) (Fin N) ℝ))).congr heq
  rw [rteMatrixMulL2_mul hm hA D _ hD hDinv hp]
  exact rteMatrixMulL2_eq_self_of_eq_one hm hA hp heq Q

/-- Cancellation of `D⁻¹ * D` for pointwise invertible continuous matrix fields on
`rteClosedPrism n A a b`. -/
theorem rteMatrixMulL2_inv_mul_cancel {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m) (hA : 0 ≤ A)
    {D : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ}
    (hD : ContinuousOn D (rteClosedPrism n A a b))
    (hDinv : ContinuousOn (fun x ↦ (D x)⁻¹) (rteClosedPrism n A a b))
    (hUnit : ∀ x ∈ rteClosedPrism n A a b, IsUnit (D x)) (Q : SemiDiscreteL2 N n m a b) :
    rteMatrixMulL2 hm hA (fun x ↦ (D x)⁻¹) hDinv (rteMatrixMulL2 hm hA D hD Q) = Q := by
  have heq : ∀ x ∈ rteClosedPrism n A a b, (D x)⁻¹ * D x = 1 := fun x hx ↦
    Matrix.nonsing_inv_mul (D x) ((Matrix.isUnit_iff_isUnit_det (D x)).mp (hUnit x hx))
  have hp : ContinuousOn (fun x ↦ (D x)⁻¹ * D x) (rteClosedPrism n A a b) :=
    (continuousOn_const (c := (1 : Matrix (Fin N) (Fin N) ℝ))).congr heq
  rw [rteMatrixMulL2_mul hm hA _ D hDinv hD hp]
  exact rteMatrixMulL2_eq_self_of_eq_one hm hA hp heq Q

/-- Commutation of the Carleman weight multiplier `carlemanWeightL2 a b lam` with
`rteMatrixMulL2`. -/
theorem carlemanWeightL2_rteMatrixMulL2 {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m) (hA : 0 ≤ A)
    (lam : ℝ) (M : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ)
    (hM : ContinuousOn M (rteClosedPrism n A a b)) (Q : SemiDiscreteL2 N n m a b) :
    carlemanWeightL2 a b lam (rteMatrixMulL2 hm hA M hM Q) =
      rteMatrixMulL2 hm hA M hM (carlemanWeightL2 a b lam Q) := by
  apply PiLp.ext; intro j; apply PiLp.ext; intro k; apply Lp.ext
  have hq : ∀ᵐ y ∂volume.restrict (Ioo a b), ∀ s : Fin N,
      (carlemanWeightL2 a b lam Q j s : ℝ → ℝ) y = Real.exp (lam * y) * Q j s y :=
    eventually_all.mpr fun s ↦ carlemanWeightL2_apply_ae a b lam Q j s
  filter_upwards [carlemanWeightL2_apply_ae a b lam (rteMatrixMulL2 hm hA M hM Q) j k,
    rteMatrixMulL2_apply_ae hm hA M hM Q j k,
    rteMatrixMulL2_apply_ae hm hA M hM (carlemanWeightL2 a b lam Q) j k, hq]
    with y hcw hmul1 hmul2 hqs
  rw [hcw, hmul1, hmul2, Finset.mul_sum]
  exact sum_congr rfl fun s _ ↦ by rw [hqs s]; ring

/-- Squared `L²` norm upper bound for `rteMatrixMulL2` from an entrywise bound on
`rteClosedPrism n A a b`. -/
theorem norm_sq_rteMatrixMulL2_le_of_entry_bound {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m) (hA : 0 ≤ A)
    {M : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ}
    (hM : ContinuousOn M (rteClosedPrism n A a b)) {B : ℝ}
    (hB : ∀ x ∈ rteClosedPrism n A a b, ∀ k s : Fin N, |M x k s| ≤ B)
    (Q : SemiDiscreteL2 N n m a b) :
    ‖rteMatrixMulL2 hm hA M hM Q‖ ^ 2 ≤ ((N : ℝ) * B) ^ 2 * ‖Q‖ ^ 2 :=
  norm_sq_matrixMul_le_of_entry_bound hm hA hM hB Q

/-- Operator-norm upper bound for `rteMatrixMulL2` from a nonnegative entrywise bound. -/
theorem norm_rteMatrixMulL2_le_of_entry_bound {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m) (hA : 0 ≤ A)
    {M : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ}
    (hM : ContinuousOn M (rteClosedPrism n A a b)) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ x ∈ rteClosedPrism n A a b, ∀ k s : Fin N, |M x k s| ≤ B) :
    ‖rteMatrixMulL2 hm hA M hM‖ ≤ (N : ℝ) * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg N) hB_nn) fun Q ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hB_nn) (norm_nonneg Q))
  rw [mul_pow]; exact norm_sq_rteMatrixMulL2_le_of_entry_bound hm hA hM hB Q

/-- Squared `L²` coercivity for `rteMatrixMulL2` lifted from a uniform pointwise Euclidean lower
bound across `rteClosedPrism n A a b`. -/
theorem norm_sq_rteMatrixMulL2_ge_of_pointwise {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m) (hA : 0 ≤ A)
    {M : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ}
    (hM : ContinuousOn M (rteClosedPrism n A a b)) {μ : ℝ} (hμ_nn : 0 ≤ μ)
    (hμ : ∀ x ∈ rteClosedPrism n A a b, ∀ v : EuclideanSpace ℝ (Fin N),
      μ * ‖v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (M x) v‖ ^ 2)
    (Q : SemiDiscreteL2 N n m a b) :
    μ * ‖Q‖ ^ 2 ≤ ‖rteMatrixMulL2 hm hA M hM Q‖ ^ 2 := by
  rw [norm_sq_eq_sum_integral, norm_sq_eq_sum_integral, Finset.mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hl : ∀ s : Fin N, Integrable (fun y ↦ (Q j s y) ^ 2) (volume.restrict (Ioo a b)) :=
    fun s ↦ by simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (Q j s)).integrable_sq
  have hr : ∀ k : Fin N, Integrable (fun y ↦ (rteMatrixMulL2 hm hA M hM Q j k y) ^ 2)
      (volume.restrict (Ioo a b)) := fun k ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (rteMatrixMulL2 hm hA M hM Q j k)).integrable_sq
  rw [← finset_sum_op_integral univ (fun s _ ↦ hl s),
    ← finset_sum_op_integral univ (fun k _ ↦ hr k), ← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ mul_nonneg hμ_nn (sum_nonneg fun _ _ ↦ sq_nonneg _))
    (finset_sum_op_integrable univ fun k _ ↦ hr k) ?_
  have hall : ∀ᵐ y ∂volume.restrict (Ioo a b), ∀ k : Fin N,
      (rteMatrixMulL2 hm hA M hM Q j k : ℝ → ℝ) y =
        ∑ s : Fin N, M (rteGridPoint A (interiorToFullGrid hm j) y) k s * Q j s y :=
    eventually_all.mpr fun k ↦ rteMatrixMulL2_apply_ae hm hA M hM Q j k
  filter_upwards [hall, ae_restrict_mem measurableSet_Ioo] with y hy hyI
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun s ↦ Q j s y
  let x := rteGridPoint A (interiorToFullGrid hm j) y
  have hnr : ∑ k : Fin N, (rteMatrixMulL2 hm hA M hM Q j k y) ^ 2 =
      ‖Matrix.toEuclideanLin (M x) v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; refine sum_congr rfl fun k _ ↦ ?_
    rw [hy k, Real.norm_eq_abs, sq_abs]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, v, x]
  have hnv : ‖v‖ ^ 2 = ∑ s : Fin N, (Q j s y) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs, v]
  rw [hnr, ← hnv]
  exact hμ x (rteGridPoint_mem_rteClosedPrism hA _ (Ioo_subset_Icc_self hyI)) v

/-! ### Section 2: Semi-Discrete Linear and Normalized Linear Operators -/

/-- Bounded linear value embedding `SemiDiscreteH10 N n m a b h →L[ℝ] SemiDiscreteL2`. -/
@[expose] def semiDiscreteH10ValueL (N n m : ℕ) (a b h : ℝ) :
    SemiDiscreteH10 N n m a b h →L[ℝ] SemiDiscreteL2 N n m a b :=
  (SemiDiscreteH10.value (N := N) (n := n) (m := m) (a := a) (b := b) (h := h)).mkContinuous 1
    fun u ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u); rw [u.norm_sq_eq]
      have h1 : 0 ≤ ∑ i : Fin n, ‖u.diffX i‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [h1, sq_nonneg ‖u.derivY‖]

@[simp] theorem semiDiscreteH10ValueL_apply {N n m : ℕ} {a b h : ℝ}
    (u : SemiDiscreteH10 N n m a b h) : semiDiscreteH10ValueL N n m a b h u = u.value := rfl

/-- Bounded linear centered horizontal finite-difference operator
`SemiDiscreteH10 N n m a b h →L[ℝ] SemiDiscreteL2`. -/
@[expose] def semiDiscreteH10DiffXL (N n m : ℕ) (a b h : ℝ) (k : Fin n) :
    SemiDiscreteH10 N n m a b h →L[ℝ] SemiDiscreteL2 N n m a b :=
  (SemiDiscreteH10.diffX (N := N) (n := n) (m := m) (a := a) (b := b) (h := h) k).mkContinuous 1
    fun u ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u); rw [u.norm_sq_eq]
      have h1 : ‖u.diffX k‖ ^ 2 ≤ ∑ i : Fin n, ‖u.diffX i‖ ^ 2 :=
        single_le_sum (f := fun i ↦ ‖u.diffX i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ k)
      linarith [sq_nonneg ‖u.value‖, sq_nonneg ‖u.derivY‖]

@[simp] theorem semiDiscreteH10DiffXL_apply {N n m : ℕ} {a b h : ℝ} (k : Fin n)
    (u : SemiDiscreteH10 N n m a b h) :
    semiDiscreteH10DiffXL N n m a b h k u = u.diffX k := rfl

/-- Bounded linear vertical weak-derivative operator
`SemiDiscreteH10 N n m a b h →L[ℝ] SemiDiscreteL2`. -/
@[expose] def semiDiscreteH10DerivYL (N n m : ℕ) (a b h : ℝ) :
    SemiDiscreteH10 N n m a b h →L[ℝ] SemiDiscreteL2 N n m a b :=
  (SemiDiscreteH10.derivY (N := N) (n := n) (m := m) (a := a) (b := b) (h := h)).mkContinuous 1
    fun u ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg u); rw [u.norm_sq_eq]
      have h1 : 0 ≤ ∑ i : Fin n, ‖u.diffX i‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [sq_nonneg ‖u.value‖, h1]

@[simp] theorem semiDiscreteH10DerivYL_apply {N n m : ℕ} {a b h : ℝ}
    (u : SemiDiscreteH10 N n m a b h) : semiDiscreteH10DerivYL N n m a b h u = u.derivY := rfl

/-- Linear semi-discrete RTE differential operator on `SemiDiscreteH1 N n m a b`:
$L^h(W^h) = D_N^h W_y^h + \sum_{i=1}^n A_i^h W_{x_i}^h$. -/
def rteSemiDiscreteLinOp (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (h : ℝ) :
    SemiDiscreteH1 N n m a b →ₗ[ℝ] SemiDiscreteL2 N n m a b :=
  (rteMatrixMulL2 hm hA (rtePrincipalMatrix n d N)
      (continuousOn_rtePrincipalMatrix d N hn ha)).toLinearMap.comp (semiDiscreteDerivY hm) +
    ∑ i : Fin n, (rteMatrixMulL2 hm hA (rteGalerkinMatrixX n d N i)
      (continuousOn_rteGalerkinMatrixX d N i hn ha)).toLinearMap.comp (semiDiscreteDiffX hm h i)

theorem rteSemiDiscreteLinOp_apply {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (h : ℝ) (W : SemiDiscreteH1 N n m a b) :
    rteSemiDiscreteLinOp n m A a b d N hm hn hA ha h W =
      rteMatrixMulL2 hm hA (rtePrincipalMatrix n d N)
          (continuousOn_rtePrincipalMatrix d N hn ha) (semiDiscreteDerivY hm W) +
        ∑ i : Fin n, rteMatrixMulL2 hm hA (rteGalerkinMatrixX n d N i)
          (continuousOn_rteGalerkinMatrixX d N i hn ha) (semiDiscreteDiffX hm h i W) := by
  simp [rteSemiDiscreteLinOp]

/-- Continuous linear version of `rteSemiDiscreteLinOp` on `SemiDiscreteH10 N n m a b h`. -/
def rteSemiDiscreteLinOpH10 (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (h : ℝ) :
    SemiDiscreteH10 N n m a b h →L[ℝ] SemiDiscreteL2 N n m a b :=
  (rteMatrixMulL2 hm hA (rtePrincipalMatrix n d N)
      (continuousOn_rtePrincipalMatrix d N hn ha)).comp (semiDiscreteH10DerivYL N n m a b h) +
    ∑ i : Fin n, (rteMatrixMulL2 hm hA (rteGalerkinMatrixX n d N i)
      (continuousOn_rteGalerkinMatrixX d N i hn ha)).comp (semiDiscreteH10DiffXL N n m a b h i)

theorem rteSemiDiscreteLinOpH10_apply {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (h : ℝ) (u : SemiDiscreteH10 N n m a b h) :
    rteSemiDiscreteLinOpH10 n m A a b d N hm hn hA ha h u =
      rteSemiDiscreteLinOp n m A a b d N hm hn hA ha h (u.toH1 hm) := by
  simp [rteSemiDiscreteLinOpH10, rteSemiDiscreteLinOp,
    u.derivY_eq_semiDiscreteDerivY hm, u.diffX_eq_semiDiscreteDiffX hm]

/-- Literal-principal-matrix variant of `rteSemiDiscreteLinOp` using `M_N + A_{n+1}`. -/
def rteSemiDiscreteLinOpLit (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (h : ℝ) :
    SemiDiscreteH1 N n m a b →ₗ[ℝ] SemiDiscreteL2 N n m a b :=
  (rteMatrixMulL2 hm hA (rtePrincipalMatrixLit n d N)
      (continuousOn_rtePrincipalMatrixLit d N hn ha)).toLinearMap.comp (semiDiscreteDerivY hm) +
    ∑ i : Fin n, (rteMatrixMulL2 hm hA (rteGalerkinMatrixX n d N i)
      (continuousOn_rteGalerkinMatrixX d N i hn ha)).toLinearMap.comp (semiDiscreteDiffX hm h i)

theorem rteSemiDiscreteLinOpLit_apply {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (ha : 0 < a) (h : ℝ) (W : SemiDiscreteH1 N n m a b) :
    rteSemiDiscreteLinOpLit n m A a b d N hm hn hA ha h W =
      rteMatrixMulL2 hm hA (rtePrincipalMatrixLit n d N)
          (continuousOn_rtePrincipalMatrixLit d N hn ha) (semiDiscreteDerivY hm W) +
        ∑ i : Fin n, rteMatrixMulL2 hm hA (rteGalerkinMatrixX n d N i)
          (continuousOn_rteGalerkinMatrixX d N i hn ha) (semiDiscreteDiffX hm h i W) := by
  simp [rteSemiDiscreteLinOpLit]

/-- Normalized linear semi-discrete transport operator:
$W_y^h + \sum_{i=1}^n G_i^h W_{x_i}^h$ on `SemiDiscreteH1 N n m a b`. -/
def rteSemiDiscreteNormLinOp (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) (h : ℝ) :
    SemiDiscreteH1 N n m a b →ₗ[ℝ] SemiDiscreteL2 N n m a b :=
  semiDiscreteDerivY hm +
    ∑ i : Fin n, (rteMatrixMulL2 hm hA (rteNormalizedMatrixG n d N i)
      (continuousOn_rteNormalizedMatrixG i hn hd ha)).toLinearMap.comp (semiDiscreteDiffX hm h i)

theorem rteSemiDiscreteNormLinOp_apply {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) (h : ℝ)
    (W : SemiDiscreteH1 N n m a b) :
    rteSemiDiscreteNormLinOp n m A a b d N hm hn hA hd ha h W =
      semiDiscreteDerivY hm W +
        ∑ i : Fin n, rteMatrixMulL2 hm hA (rteNormalizedMatrixG n d N i)
          (continuousOn_rteNormalizedMatrixG i hn hd ha) (semiDiscreteDiffX hm h i W) := by
  simp [rteSemiDiscreteNormLinOp]

/-- Continuous linear normalized transport operator on `SemiDiscreteH10 N n m a b h`. -/
def rteSemiDiscreteNormLinOpH10 (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) (h : ℝ) :
    SemiDiscreteH10 N n m a b h →L[ℝ] SemiDiscreteL2 N n m a b :=
  semiDiscreteH10DerivYL N n m a b h +
    ∑ i : Fin n, (rteMatrixMulL2 hm hA (rteNormalizedMatrixG n d N i)
      (continuousOn_rteNormalizedMatrixG i hn hd ha)).comp (semiDiscreteH10DiffXL N n m a b h i)

theorem rteSemiDiscreteNormLinOpH10_apply {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) (h : ℝ)
    (u : SemiDiscreteH10 N n m a b h) :
    rteSemiDiscreteNormLinOpH10 n m A a b d N hm hn hA hd ha h u =
      rteSemiDiscreteNormLinOp n m A a b d N hm hn hA hd ha h (u.toH1 hm) := by
  simp [rteSemiDiscreteNormLinOpH10, rteSemiDiscreteNormLinOp,
    u.derivY_eq_semiDiscreteDerivY hm, u.diffX_eq_semiDiscreteDiffX hm]

/-- Literal-matrix normalized linear transport operator using `rteNormalizedMatrixGLit`. -/
def rteSemiDiscreteNormLinOpLit (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) (h : ℝ) :
    SemiDiscreteH1 N n m a b →ₗ[ℝ] SemiDiscreteL2 N n m a b :=
  semiDiscreteDerivY hm +
    ∑ i : Fin n, (rteMatrixMulL2 hm hA (rteNormalizedMatrixGLit n d N i)
      (continuousOn_rteNormalizedMatrixGLit i hn hd ha)).toLinearMap.comp
      (semiDiscreteDiffX hm h i)

theorem rteSemiDiscreteNormLinOpLit_apply {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) (h : ℝ)
    (W : SemiDiscreteH1 N n m a b) :
    rteSemiDiscreteNormLinOpLit n m A a b d N hm hn hA hd ha h W =
      semiDiscreteDerivY hm W +
        ∑ i : Fin n, rteMatrixMulL2 hm hA (rteNormalizedMatrixGLit n d N i)
          (continuousOn_rteNormalizedMatrixGLit i hn hd ha) (semiDiscreteDiffX hm h i W) := by
  simp [rteSemiDiscreteNormLinOpLit]

private lemma rteMatrixMulL2_principal_cancel_aux {N n m : ℕ} {A a b : ℝ} (hm : 2 ≤ m)
    (hA : 0 ≤ A) {D G X : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin N) (Fin N) ℝ}
    (hD : ContinuousOn D (rteClosedPrism n A a b))
    (hG : ContinuousOn G (rteClosedPrism n A a b))
    (hX : ContinuousOn X (rteClosedPrism n A a b))
    (hEq : ∀ x ∈ rteClosedPrism n A a b, D x * G x = X x) (Q : SemiDiscreteL2 N n m a b) :
    rteMatrixMulL2 hm hA D hD (rteMatrixMulL2 hm hA G hG Q) = rteMatrixMulL2 hm hA X hX Q := by
  have hp : ContinuousOn (fun x ↦ D x * G x) (rteClosedPrism n A a b) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (Continuous.matrix_mul (continuousOn_iff_continuous_domRestrict.mp hD)
        (continuousOn_iff_continuous_domRestrict.mp hG))
  rw [rteMatrixMulL2_mul hm hA _ _ _ _ hp]
  apply PiLp.ext; intro j; apply PiLp.ext; intro k; apply Lp.ext
  filter_upwards [rteMatrixMulL2_apply_ae hm hA _ hp Q j k,
    rteMatrixMulL2_apply_ae hm hA _ hX Q j k, ae_restrict_mem measurableSet_Ioo] with y h1 h2 hy
  rw [h1, h2, hEq _ (rteGridPoint_mem_rteClosedPrism hA _ (Ioo_subset_Icc_self hy))]

/-- Exact factorization `D_N (W_y + ∑ G_i W_{x_i}) = D_N W_y + ∑ A_i W_{x_i}` in
`SemiDiscreteL2 N n m a b`. -/
theorem rteMatrixMulL2_principal_normLinOp_eq {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) (h : ℝ)
    (W : SemiDiscreteH1 N n m a b) :
    rteMatrixMulL2 hm hA (rtePrincipalMatrix n d N)
        (continuousOn_rtePrincipalMatrix d N hn ((rteInvertibilityThreshold_pos A d N).trans_le ha))
        (rteSemiDiscreteNormLinOp n m A a b d N hm hn hA hd ha h W) =
      rteSemiDiscreteLinOp n m A a b d N hm hn hA
        ((rteInvertibilityThreshold_pos A d N).trans_le ha) h W := by
  rw [rteSemiDiscreteNormLinOp_apply, map_add, map_sum, rteSemiDiscreteLinOp_apply]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ ↦
    rteMatrixMulL2_principal_cancel_aux hm hA _ _ _ (fun x hx ↦ ?_) _)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rtePrincipalMatrix hn hd ha hx)
  rw [rteNormalizedMatrixG_def, ← mul_assoc, Matrix.mul_nonsing_inv _ hdet, one_mul]

/-- Literal-matrix factorization
`D_N^{lit} (W_y + ∑ G_i^{lit} W_{x_i}) = D_N^{lit} W_y + ∑ A_i W_{x_i}`. -/
theorem rteMatrixMulL2_principalLit_normLinOp_eq {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) (h : ℝ)
    (W : SemiDiscreteH1 N n m a b) :
    rteMatrixMulL2 hm hA (rtePrincipalMatrixLit n d N)
        (continuousOn_rtePrincipalMatrixLit d N hn
          ((rteInvertibilityThreshold_pos A d N).trans_le ha))
        (rteSemiDiscreteNormLinOpLit n m A a b d N hm hn hA hd ha h W) =
      rteSemiDiscreteLinOpLit n m A a b d N hm hn hA
        ((rteInvertibilityThreshold_pos A d N).trans_le ha) h W := by
  rw [rteSemiDiscreteNormLinOpLit_apply, map_add, map_sum, rteSemiDiscreteLinOpLit_apply]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ ↦
    rteMatrixMulL2_principal_cancel_aux hm hA _ _ _ (fun x hx ↦ ?_) _)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rtePrincipalMatrixLit hn hd ha hx)
  rw [rteNormalizedMatrixGLit_def, ← mul_assoc, Matrix.mul_nonsing_inv _ hdet, one_mul]

/-! ### Section 3: Normalized Reaction $\Phi^h$, Taylor Bounds, and PDE Residual -/

/-- Continuous modal vector along interior grid line `j` at vertical height `y ∈ ℝ`, using the
Sobolev interval representative `semiDiscreteRep` projected to `[a, b]`. -/
@[expose] def semiDiscreteRepVec {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (W : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (y : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun s ↦
    semiDiscreteRep hab W (interiorToFullGrid hm j) s (projIcc a b hab.le y)

@[simp] theorem semiDiscreteRepVec_apply {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (W : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (y : ℝ) (s : Fin N) :
    semiDiscreteRepVec hm hab W j y s =
      semiDiscreteRep hab W (interiorToFullGrid hm j) s (projIcc a b hab.le y) := rfl

theorem continuous_semiDiscreteRepVec {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (W : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) :
    Continuous (semiDiscreteRepVec hm hab W j) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp <| continuous_pi fun s ↦
    (semiDiscreteRep hab W (interiorToFullGrid hm j) s).continuous.comp continuous_projIcc

theorem norm_semiDiscreteRepVec_le {N n m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (y : ℝ) :
    ‖semiDiscreteRepVec hm hab W j y‖ ≤
      Real.sqrt N * TauCeti.sobolevIntervalConst (b - a) * semiDiscreteH1Norm hm h W := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (TauCeti.sobolevIntervalConst_nonneg _)) (semiDiscreteH1Norm_nonneg hm h W))
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hcomp : ∀ s : Fin N, ‖semiDiscreteRepVec hm hab W j y s‖ ^ 2 ≤
      TauCeti.sobolevIntervalConst (b - a) ^ 2 * semiDiscreteH1Norm hm h W ^ 2 := fun s ↦ by
    rw [Real.norm_eq_abs, sq_abs, ← sq_abs (semiDiscreteRepVec hm hab W j y s), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_semiDiscreteRep_interior_le hm hab h W j s (projIcc a b hab.le y)) 2
  calc ∑ s : Fin N, ‖semiDiscreteRepVec hm hab W j y s‖ ^ 2
      ≤ ∑ _ : Fin N, TauCeti.sobolevIntervalConst (b - a) ^ 2 *
          semiDiscreteH1Norm hm h W ^ 2 := sum_le_sum fun s _ ↦ hcomp s
    _ = (N : ℝ) * TauCeti.sobolevIntervalConst (b - a) ^ 2 * semiDiscreteH1Norm hm h W ^ 2 := by
        simp [mul_assoc]

/-- Normalized nonlinear reaction vector $\Phi^h(v, \mathbf{x}) = (D_N(\mathbf{x}))^{-1}
F(v, \mathbf{x})$ from `(4.3)`. -/
@[expose] def rteNormalizedReaction (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)⁻¹ (rteNonlinearReaction n d μs K v x)

theorem rteNormalizedReaction_def (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNormalizedReaction n d μs K v x =
      Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)⁻¹ (rteNonlinearReaction n d μs K v x) :=
  rfl

/-- Fréchet derivative $\Phi_1(v, \mathbf{x}) = (D_N(\mathbf{x}))^{-1} \circ F_1(v, \mathbf{x})$
from `(4.6)`. -/
@[expose] def rteNormalizedReactionDeriv (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)⁻¹).toContinuousLinearMap.comp
    (rteNonlinearReactionDeriv n d μs K v x)

theorem rteNormalizedReactionDeriv_def (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNormalizedReactionDeriv n d μs K v x =
      (Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)⁻¹).toContinuousLinearMap.comp
        (rteNonlinearReactionDeriv n d μs K v x) := rfl

/-- First-order Taylor remainder $\Phi_2^h(v_1, v_2, \mathbf{x}) = \Phi^h(v_2, \mathbf{x}) -
\Phi^h(v_1, \mathbf{x}) - \Phi_1(v_1, \mathbf{x})(v_2 - v_1)$ from `(4.6)`. -/
@[expose] def rteNormalizedReactionRem (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin N) :=
  rteNormalizedReaction n d μs K v₂ x - rteNormalizedReaction n d μs K v₁ x -
    rteNormalizedReactionDeriv n d μs K v₁ x (v₂ - v₁)

theorem rteNormalizedReactionRem_def (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNormalizedReactionRem n d μs K v₁ v₂ x =
      rteNormalizedReaction n d μs K v₂ x - rteNormalizedReaction n d μs K v₁ x -
        rteNormalizedReactionDeriv n d μs K v₁ x (v₂ - v₁) := rfl

theorem rteNormalizedReactionRem_eq_mul_rem (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNormalizedReactionRem n d μs K v₁ v₂ x =
      Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)⁻¹
        (rteNonlinearReactionRem n d μs K v₁ v₂ x) := by
  simp only [rteNormalizedReactionRem_def, rteNormalizedReaction_def,
    rteNormalizedReactionDeriv_def, rteNonlinearReactionRem_def, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', map_sub]

/-- Exact Taylor decomposition `(4.6)` of $\Phi^h(v_2, \mathbf{x})$ around $v_1$. -/
theorem rteNormalizedReaction_eq_add_deriv_add_rem (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNormalizedReaction n d μs K v₂ x =
      rteNormalizedReaction n d μs K v₁ x +
        rteNormalizedReactionDeriv n d μs K v₁ x (v₂ - v₁) +
        rteNormalizedReactionRem n d μs K v₁ v₂ x := by
  rw [rteNormalizedReactionRem_def]; abel

/-- Pointwise Fréchet differentiability of $v \mapsto \Phi^h(v, \mathbf{x})$. -/
theorem hasFDerivAt_rteNormalizedReaction {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) :
    HasFDerivAt (fun w ↦ rteNormalizedReaction n d μs K w x)
      (rteNormalizedReactionDeriv n d μs K v x) v :=
  ((Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)⁻¹).toContinuousLinearMap.hasFDerivAt.comp
    v (hasFDerivAt_rteNonlinearReaction hn hA ha hab hd μs hK v hx))

/-- Joint continuity of $(v, \mathbf{x}) \mapsto \Phi^h(v, \mathbf{x})$ on
$\mathbb{R}^N \times \overline{\Omega}$. -/
theorem continuousOn_rteNormalizedReaction {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d))) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      rteNormalizedReaction n d μs K p.1 p.2) (univ ×ˢ rteClosedPrism n A a b) :=
  continuousOn_toEuclideanLin_op
    ((continuousOn_rtePrincipalMatrix_inv (n := n) (A := A) (b := b) (N := N) hn hd ha).comp
      continuousOn_snd fun _ hp ↦ hp.2)
    (continuousOn_rteNonlinearReaction (N := N) hn hA
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd hμ hK)

/-- Uniform quantitative Taylor bounds `(4.5)`--`(4.61)` for $\Phi^h$, $\Phi_1$, and $\Phi_2^h$
across $\overline{\Omega}$ and bounded modal balls $\|v\| \le M$. -/
theorem exists_rteNormalizedReaction_taylor_bounds {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ CΦ > 0, ∀ x ∈ rteClosedPrism n A a b,
      (∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ ≤ M →
        ‖rteNormalizedReaction n d μs K v x‖ ≤ CΦ ∧
          ‖rteNormalizedReactionDeriv n d μs K v x‖ ≤ CΦ) ∧
      (∀ v₁ v₂ : EuclideanSpace ℝ (Fin N), ‖v₁‖ ≤ M → ‖v₂‖ ≤ M →
        ‖rteNormalizedReactionDeriv n d μs K v₁ x -
            rteNormalizedReactionDeriv n d μs K v₂ x‖ ≤ CΦ * ‖v₁ - v₂‖ ∧
          ‖rteNormalizedReactionRem n d μs K v₁ v₂ x‖ ≤ CΦ * ‖v₂ - v₁‖ ^ 2) := by
  have ha_pos : 0 < a := (rteInvertibilityThreshold_pos A d N).trans_le ha
  obtain ⟨CF, hCF_pos, hF⟩ :=
    exists_rteNonlinearReaction_taylor_bounds (N := N) hn hA ha_pos hab hd hμ hK hM
  let Dnorm : ℝ := (N : ℝ) * rtePrincipalInvBound A d N + 1
  have hDnorm_pos : 0 < Dnorm := by have := rtePrincipalInvBound_pos A d N; positivity
  have hDlin : ∀ x ∈ rteClosedPrism n A a b,
      ‖(Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)⁻¹).toContinuousLinearMap‖ ≤ Dnorm :=
    fun x hx ↦ ContinuousLinearMap.opNorm_le_bound _ hDnorm_pos.le fun v ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg hDnorm_pos.le (norm_nonneg v))
      rw [LinearMap.coe_toContinuousLinearMap', mul_pow]
      have hsq : ((N : ℝ) * rtePrincipalInvBound A d N) ^ 2 ≤ Dnorm ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg N) (rtePrincipalInvBound_pos A d N).le)
          (by dsimp [Dnorm]; linarith) 2
      exact (norm_toEuclideanLin_sq_le_entry _ (abs_rtePrincipalMatrix_inv_le hn hd ha hx) v).trans
        (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
  refine ⟨Dnorm * CF, mul_pos hDnorm_pos hCF_pos, fun x hx ↦ ⟨fun v hv ↦ ⟨?_, ?_⟩,
      fun v₁ v₂ hv₁ hv₂ ↦ ⟨?_, ?_⟩⟩⟩
  · rw [rteNormalizedReaction_def]
    exact ((Matrix.toEuclideanLin
      (rtePrincipalMatrix n d N x)⁻¹).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul (hDlin x hx) ((hF x hx).1 v hv).1 (norm_nonneg _) hDnorm_pos.le)
  · rw [rteNormalizedReactionDeriv_def]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hDlin x hx) ((hF x hx).1 v hv).2 (norm_nonneg _) hDnorm_pos.le)
  · rw [rteNormalizedReactionDeriv_def, rteNormalizedReactionDeriv_def,
      ← ContinuousLinearMap.comp_sub]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hDlin x hx) ((hF x hx).2 v₁ v₂ hv₁ hv₂).1 (norm_nonneg _)
        hDnorm_pos.le)).trans_eq (by ring)
  · rw [rteNormalizedReactionRem_eq_mul_rem]
    exact (((Matrix.toEuclideanLin
      (rtePrincipalMatrix n d N x)⁻¹).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul (hDlin x hx) ((hF x hx).2 v₁ v₂ hv₁ hv₂).2 (norm_nonneg _)
        hDnorm_pos.le)).trans_eq (by ring)

private lemma memLp_nonlinOp_entry {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (W : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (k : Fin N) :
    MemLp (fun y ↦ rteNonlinearReaction n d μs K (semiDiscreteRepVec hm hab W j y)
      (rteGridPoint A (interiorToFullGrid hm j) y) k) 2 (volume.restrict (Ioo a b)) := by
  have hc : ContinuousOn (fun y ↦ rteNonlinearReaction n d μs K (semiDiscreteRepVec hm hab W j y)
      (rteGridPoint A (interiorToFullGrid hm j) y) k) (Icc a b) :=
    ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn
      ((continuousOn_rteNonlinearReaction (N := N) hn hA ha hab hd hμ hK).comp
        (((continuous_semiDiscreteRepVec hm hab W j).prodMk
          (continuous_rteGridPoint A (interiorToFullGrid hm j))).continuousOn)
        fun y hy ↦ ⟨trivial, rteGridPoint_mem_rteClosedPrism hA.le _ hy⟩)
  by_cases hlt : a < b
  · obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc
    refine MemLp.of_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hB y (Ioo_subset_Icc_self hy)
  · rw [Ioo_eq_empty hlt, Measure.restrict_empty]; simp

/-- Semi-discrete nonlinear reaction operator $F^h(W^h, \mathbf{x}^h)$ mapping
`SemiDiscreteH1 N n m a b` into `SemiDiscreteL2 N n m a b`. -/
def rteSemiDiscreteNonlinOp (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (W : SemiDiscreteH1 N n m a b) : SemiDiscreteL2 N n m a b :=
  mkSemiDiscreteL2
    (fun j k y ↦ rteNonlinearReaction n d μs K (semiDiscreteRepVec hm hab W j y)
      (rteGridPoint A (interiorToFullGrid hm j) y) k)
    (fun j k ↦ memLp_nonlinOp_entry hm hn hA ha hab hd hμ hK W j k)

theorem rteSemiDiscreteNonlinOp_apply_ae {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (W : SemiDiscreteH1 N n m a b) (j : InteriorGridIndex n m) (k : Fin N) :
    (rteSemiDiscreteNonlinOp n m A a b d N hm hn hA ha hab hd μs hμ K hK W j k : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)]
      fun y ↦ rteNonlinearReaction n d μs K (semiDiscreteRepVec hm hab W j y)
        (rteGridPoint A (interiorToFullGrid hm j) y) k :=
  mkSemiDiscreteL2_apply_ae _ _ j k

/-- Normalized nonlinear reaction operator $\Phi^h(W^h, \mathbf{x}^h) = (D_N^h)^{-1}
F^h(W^h, \mathbf{x}^h)$ in `SemiDiscreteL2 N n m a b`. -/
def rteSemiDiscreteNormNonlinOp (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (W : SemiDiscreteH1 N n m a b) : SemiDiscreteL2 N n m a b :=
  rteMatrixMulL2 hm hA.le (fun x ↦ (rtePrincipalMatrix n d N x)⁻¹)
    (continuousOn_rtePrincipalMatrix_inv hn hd ha)
    (rteSemiDiscreteNonlinOp n m A a b d N hm hn hA
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK W)

theorem rteMatrixMulL2_principal_normNonlinOp_eq {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (hab : a < b) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (W : SemiDiscreteH1 N n m a b) :
    rteMatrixMulL2 hm hA.le (rtePrincipalMatrix n d N)
        (continuousOn_rtePrincipalMatrix d N hn ((rteInvertibilityThreshold_pos A d N).trans_le ha))
        (rteSemiDiscreteNormNonlinOp n m A a b d N hm hn hA hab hd ha μs hμ K hK W) =
      rteSemiDiscreteNonlinOp n m A a b d N hm hn hA
        ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK W :=
  rteMatrixMulL2_mul_inv_cancel hm hA.le
    (continuousOn_rtePrincipalMatrix d N hn ((rteInvertibilityThreshold_pos A d N).trans_le ha))
    (continuousOn_rtePrincipalMatrix_inv hn hd ha)
    (fun _ hx ↦ isUnit_rtePrincipalMatrix hn hd ha hx) _

/-- Full semi-discrete RTE residual `(3.42)` in `SemiDiscreteL2 N n m a b`:
$D_N^h W_y^h + \sum_{i=1}^n A_i^h W_{x_i}^h + F^h(W^h, \mathbf{x}^h)$. -/
def rteSemiDiscreteResidual (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) : SemiDiscreteL2 N n m a b :=
  rteSemiDiscreteLinOp n m A a b d N hm hn hA.le ha h W +
    rteSemiDiscreteNonlinOp n m A a b d N hm hn hA ha hab hd μs hμ K hK W

theorem rteSemiDiscreteResidual_def (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) :
    rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W =
      rteSemiDiscreteLinOp n m A a b d N hm hn hA.le ha h W +
        rteSemiDiscreteNonlinOp n m A a b d N hm hn hA ha hab hd μs hμ K hK W := by
  unfold rteSemiDiscreteResidual; rfl

/-- Normalized semi-discrete RTE residual `(4.2)`--`(4.3)` in `SemiDiscreteL2 N n m a b`:
$W_y^h + \sum_{i=1}^n G_i^h W_{x_i}^h + \Phi^h(W^h, \mathbf{x}^h)$. -/
def rteSemiDiscreteNormResidual (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) : SemiDiscreteL2 N n m a b :=
  rteSemiDiscreteNormLinOp n m A a b d N hm hn hA.le hd ha h W +
    rteSemiDiscreteNormNonlinOp n m A a b d N hm hn hA hab hd ha μs hμ K hK W

theorem rteSemiDiscreteNormResidual_def (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (hab : a < b) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) :
    rteSemiDiscreteNormResidual n m A a b d N hm hn hA hab hd ha μs hμ K hK h W =
      rteSemiDiscreteNormLinOp n m A a b d N hm hn hA.le hd ha h W +
        rteSemiDiscreteNormNonlinOp n m A a b d N hm hn hA hab hd ha μs hμ K hK W := by
  unfold rteSemiDiscreteNormResidual; rfl

/-- Factorization of the full residual via `D_N` and the normalized residual `(4.62)`--`(4.63)`. -/
theorem rteSemiDiscreteResidual_eq_principal_normResidual {n m : ℕ} {A a b d : ℝ} {N : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 < A) (hab : a < b) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) :
    rteSemiDiscreteResidual n m A a b d N hm hn hA
        ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h W =
      rteMatrixMulL2 hm hA.le (rtePrincipalMatrix n d N)
        (continuousOn_rtePrincipalMatrix d N hn
          ((rteInvertibilityThreshold_pos A d N).trans_le ha))
        (rteSemiDiscreteNormResidual n m A a b d N hm hn hA hab hd ha μs hμ K hK h W) := by
  rw [rteSemiDiscreteResidual_def, rteSemiDiscreteNormResidual_def, map_add,
    rteMatrixMulL2_principal_normLinOp_eq, rteMatrixMulL2_principal_normNonlinOp_eq]

/-- Solution predicate for the semi-discrete RTE inverse boundary-value problem `(3.42)`--`(3.43)`.
-/
def IsSemiDiscreteRTESolution {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (P : SemiDiscreteBoundaryTrace N n m a b) (W : SemiDiscreteH1 N n m a b) : Prop :=
  rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W = 0 ∧
    semiDiscreteTrace hm hab W = P

theorem isSemiDiscreteRTESolution_iff {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (P : SemiDiscreteBoundaryTrace N n m a b) (W : SemiDiscreteH1 N n m a b) :
    IsSemiDiscreteRTESolution hm hn hA ha hab hd μs hμ K hK h P W ↔
      rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W = 0 ∧
        semiDiscreteTrace hm hab W = P := Iff.rfl

/-! ### Section 4: Corollary 4.1 — Coercivity of $D_N^h$ on Transport Residuals -/

/-- **Corollary 4.1 (pointwise homogeneous Euclidean form)**: at every interior grid point
`(j, y)` in $\Omega^h$, $\|D_N^h W_y^h + \sum_i A_i^h W_{x_i}^h\|^2 \ge C_3 \|W_y^h +
\sum_i G_i^h W_{x_i}^h\|^2$. -/
theorem corollary4_1_pointwise {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (j : InteriorGridIndex n m) {y : ℝ} (hy : y ∈ Icc a b)
    (wy : EuclideanSpace ℝ (Fin N)) (wx : Fin n → EuclideanSpace ℝ (Fin N)) :
    (rtePrincipalInvBound A d N)⁻¹ ^ 2 *
        ‖wy + ∑ i : Fin n, Matrix.toEuclideanLin
          (rteNormalizedMatrixG n d N i (rteGridPoint A (interiorToFullGrid hm j) y)) (wx i)‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin
          (rtePrincipalMatrix n d N (rteGridPoint A (interiorToFullGrid hm j) y)) wy +
        ∑ i : Fin n, Matrix.toEuclideanLin
          (rteGalerkinMatrixX n d N i (rteGridPoint A (interiorToFullGrid hm j) y)) (wx i)‖ ^ 2 :=
  norm_sq_principal_transport_ge hn hd ha (rteGridPoint_mem_rteClosedPrism hA _ hy) wy wx

/-- **Corollary 4.1 (pointwise inhomogeneous form `(4.62)`--`(4.63)`)**: including the reaction
term $F^h$ and normalized reaction $\Phi^h = (D_N^h)^{-1} F^h$ at every `(j, y)`. -/
theorem corollary4_1_pointwise_inhomogeneous {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (j : InteriorGridIndex n m) {y : ℝ} (hy : y ∈ Icc a b)
    (wy : EuclideanSpace ℝ (Fin N)) (wx : Fin n → EuclideanSpace ℝ (Fin N))
    (F : EuclideanSpace ℝ (Fin N)) :
    (rtePrincipalInvBound A d N)⁻¹ ^ 2 *
        ‖wy + (∑ i : Fin n, Matrix.toEuclideanLin
            (rteNormalizedMatrixG n d N i (rteGridPoint A (interiorToFullGrid hm j) y)) (wx i)) +
          Matrix.toEuclideanLin
            (rtePrincipalMatrix n d N (rteGridPoint A (interiorToFullGrid hm j) y))⁻¹ F‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin
          (rtePrincipalMatrix n d N (rteGridPoint A (interiorToFullGrid hm j) y)) wy +
        (∑ i : Fin n, Matrix.toEuclideanLin
          (rteGalerkinMatrixX n d N i (rteGridPoint A (interiorToFullGrid hm j) y)) (wx i)) +
        F‖ ^ 2 :=
  norm_sq_principal_transport_add_ge hn hd ha (rteGridPoint_mem_rteClosedPrism hA _ hy) wy wx F

/-- **Corollary 4.1 ($L_N^{2,h}$ operator form)**:
`C_3 * ‖rteSemiDiscreteNormLinOp W‖² ≤ ‖rteSemiDiscreteLinOp W‖²`. -/
theorem corollary4_1_L2 {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) (h : ℝ)
    (W : SemiDiscreteH1 N n m a b) :
    (rtePrincipalInvBound A d N)⁻¹ ^ 2 *
        ‖rteSemiDiscreteNormLinOp n m A a b d N hm hn hA hd ha h W‖ ^ 2 ≤
      ‖rteSemiDiscreteLinOp n m A a b d N hm hn hA
        ((rteInvertibilityThreshold_pos A d N).trans_le ha) h W‖ ^ 2 := by
  have ha_pos : 0 < a := (rteInvertibilityThreshold_pos A d N).trans_le ha
  rw [← rteMatrixMulL2_principal_normLinOp_eq hm hn hA hd ha h W]
  exact norm_sq_rteMatrixMulL2_ge_of_pointwise hm hA
    (continuousOn_rtePrincipalMatrix d N hn ha_pos) (sq_nonneg _)
    (fun _ hx v ↦ norm_sq_toEuclideanLin_rtePrincipalMatrix_ge hn hd ha hx v) _

/-- **Corollary 4.1 (Carleman-weighted $L_N^{2,h}$ linear operator form)**:
`C_3 * ‖e^{λ y} rteSemiDiscreteNormLinOp W‖² ≤ ‖e^{λ y} rteSemiDiscreteLinOp W‖²`. -/
theorem corollary4_1_carlemanL2 {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) (h lam : ℝ)
    (W : SemiDiscreteH1 N n m a b) :
    (rtePrincipalInvBound A d N)⁻¹ ^ 2 *
        ‖carlemanWeightL2 a b lam
          (rteSemiDiscreteNormLinOp n m A a b d N hm hn hA hd ha h W)‖ ^ 2 ≤
      ‖carlemanWeightL2 a b lam
        (rteSemiDiscreteLinOp n m A a b d N hm hn hA
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) h W)‖ ^ 2 := by
  have ha_pos : 0 < a := (rteInvertibilityThreshold_pos A d N).trans_le ha
  rw [← rteMatrixMulL2_principal_normLinOp_eq hm hn hA hd ha h W,
    carlemanWeightL2_rteMatrixMulL2 hm hA lam]
  exact norm_sq_rteMatrixMulL2_ge_of_pointwise hm hA
    (continuousOn_rtePrincipalMatrix d N hn ha_pos) (sq_nonneg _)
    (fun _ hx v ↦ norm_sq_toEuclideanLin_rtePrincipalMatrix_ge hn hd ha hx v) _

/-- **Corollary 4.1 (Carleman-weighted full residual form)** for `(4.62)`--`(4.63)`. -/
theorem corollary4_1_residual_carlemanL2 {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (hab : a < b) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h lam : ℝ) (W : SemiDiscreteH1 N n m a b) :
    (rtePrincipalInvBound A d N)⁻¹ ^ 2 *
        ‖carlemanWeightL2 a b lam
          (rteSemiDiscreteNormResidual n m A a b d N hm hn hA hab hd ha μs hμ K hK h W)‖ ^ 2 ≤
      ‖carlemanWeightL2 a b lam
        (rteSemiDiscreteResidual n m A a b d N hm hn hA
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h W)‖ ^ 2 := by
  have ha_pos : 0 < a := (rteInvertibilityThreshold_pos A d N).trans_le ha
  rw [rteSemiDiscreteResidual_eq_principal_normResidual hm hn hA hab hd ha μs hμ K hK h W,
    carlemanWeightL2_rteMatrixMulL2 hm hA.le lam]
  exact norm_sq_rteMatrixMulL2_ge_of_pointwise hm hA.le
    (continuousOn_rtePrincipalMatrix d N hn ha_pos) (sq_nonneg _)
    (fun _ hx v ↦ norm_sq_toEuclideanLin_rtePrincipalMatrix_ge hn hd ha hx v) _

/-! ### Section 5: Theorem 4.1 — Carleman Estimate `(4.8)` and Counterexample to Factor `1` -/

private lemma sum_ite_shift_le {N n m : ℕ} (valNorm : InteriorGridIndex n m → Fin N → ℝ)
    (p : InteriorGridIndex n m → Prop) [DecidablePred p]
    (ψ : ∀ j, p j → InteriorGridIndex n m)
    (hinj : ∀ j₁ (h₁ : p j₁) j₂ (h₂ : p j₂), ψ j₁ h₁ = ψ j₂ h₂ → j₁ = j₂) :
    ∑ j : InteriorGridIndex n m, ∑ s : Fin N,
      (if hj : p j then valNorm (ψ j hj) s ^ 2 else 0) ≤
      ∑ j : InteriorGridIndex n m, ∑ s : Fin N, valNorm j s ^ 2 := by
  classical
  rw [sum_comm (s := univ) (t := univ),
    sum_comm (s := univ) (t := univ) (f := fun j s ↦ valNorm j s ^ 2)]
  refine sum_le_sum fun s _ ↦ ?_
  let S := univ.filter p
  let φ : InteriorGridIndex n m → InteriorGridIndex n m := fun j ↦ if hj : p j then ψ j hj else j
  have hS : ∑ j : InteriorGridIndex n m, (if hj : p j then valNorm (ψ j hj) s ^ 2 else 0) =
      ∑ j ∈ S, valNorm (φ j) s ^ 2 := by
    rw [sum_filter]; refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : p j <;> simp [φ, hj]
  have hφ : Set.InjOn φ (S : Set (InteriorGridIndex n m)) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have h1 : p j₁ := (mem_filter.mp hj₁).2
    have h2 : p j₂ := (mem_filter.mp hj₂).2
    dsimp only [φ] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
    exact hinj j₁ h1 j₂ h2 heq
  rw [hS, ← sum_image (f := fun x ↦ valNorm x s ^ 2) fun j₁ hj₁ j₂ hj₂ ↦ hφ hj₁ hj₂]
  exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Exact same-weight Carleman horizontal finite-difference bound `(5.100)`: for all `lam : ℝ`
and `u : SemiDiscreteH10 N n m a b h`,
`‖e^{λ y} u_{x_k}‖² ≤ h⁻² ‖e^{λ y} u‖²` (with no `exp(2 λ (b - a))` loss). -/
theorem norm_sq_carlemanWeightL2_diffX_le_same_weight {N n m : ℕ} {a b h : ℝ}
    (u : SemiDiscreteH10 N n m a b h) (lam : ℝ) (k : Fin n) :
    ‖carlemanWeightL2 a b lam (u.diffX k)‖ ^ 2 ≤
      h⁻¹ ^ 2 * ‖carlemanWeightL2 a b lam u.value‖ ^ 2 := by
  let V := carlemanWeightL2 a b lam u.value
  let valNorm : InteriorGridIndex n m → Fin N → ℝ := fun j s ↦ ‖V j s‖
  have hcw_diff : ∀ j s,
      carlemanWeightL2 a b lam (u.diffX k) j s = (2 * h)⁻¹ •
        ((if hj : (j k : ℕ) + 1 < m - 1 then
            V (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s else 0) -
         (if hj : 0 < (j k : ℕ) then
            V (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s else 0)) := fun j s ↦ by
    let A := if hj : (j k : ℕ) + 1 < m - 1 then
      V (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s else 0
    let B := if hj : 0 < (j k : ℕ) then
      V (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s else 0
    let C : Lp ℝ 2 (volume.restrict (Ioo a b)) := if hj : (j k : ℕ) + 1 < m - 1 then
      u.value (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s else 0
    let D : Lp ℝ 2 (volume.restrict (Ioo a b)) := if hj : 0 < (j k : ℕ) then
      u.value (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s else 0
    have hC : (A : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun y ↦ Real.exp (lam * y) * C y := by
      by_cases hj : (j k : ℕ) + 1 < m - 1
      · filter_upwards [carlemanWeightL2_apply_ae a b lam u.value
          (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s] with y hy
        simp only [A, C, V, hj, ↓reduceDIte]; exact hy
      · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with y hy
        simp only [A, C, hj, ↓reduceDIte, hy, Pi.zero_apply, mul_zero]
    have hD : (B : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun y ↦ Real.exp (lam * y) * D y := by
      by_cases hj : 0 < (j k : ℕ)
      · filter_upwards [carlemanWeightL2_apply_ae a b lam u.value
          (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s] with y hy
        simp only [B, D, V, hj, ↓reduceDIte]; exact hy
      · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with y hy
        simp only [B, D, hj, ↓reduceDIte, hy, Pi.zero_apply, mul_zero]
    apply Lp.ext
    filter_upwards [carlemanWeightL2_apply_ae a b lam (u.diffX k) j s,
      Lp.coeFn_smul (2 * h)⁻¹ (A - B), Lp.coeFn_sub A B,
      Lp.coeFn_smul (2 * h)⁻¹ (C - D), Lp.coeFn_sub C D, hC, hD] with y h1 h2 h3 h4 h5 h6 h7
    have h1' : (carlemanWeightL2 a b lam (u.diffX k) j s : ℝ → ℝ) y =
        Real.exp (lam * y) * (((2 * h)⁻¹ • (C - D) :
          Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) y := h1
    rw [h1', h4, Pi.smul_apply, h5, h2, Pi.smul_apply, h3, Pi.sub_apply, Pi.sub_apply, h6, h7]
    simp only [smul_eq_mul]; ring
  have hdiff_le : ∀ j s, ‖carlemanWeightL2 a b lam (u.diffX k) j s‖ ^ 2 ≤
      2 * |(2 * h)⁻¹| ^ 2 *
        ((if hj : (j k : ℕ) + 1 < m - 1 then
            valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) +
         (if hj : 0 < (j k : ℕ) then
            valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0)) := fun j s ↦ by
    let A := if hj : (j k : ℕ) + 1 < m - 1 then
      V (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s else 0
    let B := if hj : 0 < (j k : ℕ) then
      V (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s else 0
    rw [hcw_diff j s, norm_smul, Real.norm_eq_abs, mul_pow]
    have htri : ‖A - B‖ ^ 2 ≤ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A B) 2).trans
        (by nlinarith [sq_nonneg (‖A‖ - ‖B‖)])
    have hA : ‖A‖ ^ 2 = if hj : (j k : ℕ) + 1 < m - 1 then
        valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0 := by
      by_cases hj : (j k : ℕ) + 1 < m - 1 <;> simp [A, valNorm, hj]
    have hB : ‖B‖ ^ 2 = if hj : 0 < (j k : ℕ) then
        valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0 := by
      by_cases hj : 0 < (j k : ℕ) <;> simp [B, valNorm, hj]
    rw [← hA, ← hB]
    exact (mul_le_mul_of_nonneg_left htri (sq_nonneg _)).trans_eq (by ring)
  have hplus := sum_ite_shift_le valNorm (fun j ↦ (j k : ℕ) + 1 < m - 1)
    (fun j hj ↦ Function.update j k ⟨(j k : ℕ) + 1, hj⟩) fun j₁ _ j₂ _ heq ↦ by
      ext i; by_cases hik : i = k
      · subst hik; have := congrArg Fin.val (congrFun heq i)
        simp only [Function.update_self] at this; omega
      · simpa [Function.update_of_ne hik] using congrArg Fin.val (congrFun heq i)
  have hminus := sum_ite_shift_le valNorm (fun j ↦ 0 < (j k : ℕ))
    (fun j _ ↦ Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) fun j₁ _ j₂ _ heq ↦ by
      ext i; by_cases hik : i = k
      · subst hik; have := congrArg Fin.val (congrFun heq i)
        simp only [Function.update_self] at this; omega
      · simpa [Function.update_of_ne hik] using congrArg Fin.val (congrFun heq i)
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  have hsum : ∑ j, ∑ s, ‖carlemanWeightL2 a b lam (u.diffX k) j s‖ ^ 2 ≤
      2 * |(2 * h)⁻¹| ^ 2 *
        ((∑ j, ∑ s, if hj : (j k : ℕ) + 1 < m - 1 then
            valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) +
         (∑ j, ∑ s, if hj : 0 < (j k : ℕ) then
            valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0)) :=
    (sum_le_sum fun j _ ↦ sum_le_sum fun s _ ↦ hdiff_le j s).trans_eq (by
      simp only [← mul_sum, sum_add_distrib, mul_add])
  have hcoeff : 2 * |(2 * h)⁻¹| ^ 2 * 2 = h⁻¹ ^ 2 := by
    rw [sq_abs, mul_inv, mul_pow, show (2⁻¹ : ℝ) ^ 2 = 1 / 4 by norm_num]; ring
  calc ∑ j, ∑ s, ‖carlemanWeightL2 a b lam (u.diffX k) j s‖ ^ 2
      ≤ 2 * |(2 * h)⁻¹| ^ 2 *
          ((∑ j, ∑ s, if hj : (j k : ℕ) + 1 < m - 1 then
              valNorm (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s ^ 2 else 0) +
           (∑ j, ∑ s, if hj : 0 < (j k : ℕ) then
              valNorm (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s ^ 2 else 0)) := hsum
    _ ≤ 2 * |(2 * h)⁻¹| ^ 2 *
          ((∑ j, ∑ s, valNorm j s ^ 2) + (∑ j, ∑ s, valNorm j s ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hplus hminus) (by positivity)
    _ = h⁻¹ ^ 2 * ∑ j, ∑ s, valNorm j s ^ 2 := by rw [← two_mul, ← mul_assoc, ← hcoeff]

/-- Weighted horizontal transport bound `(5.2)`:
`‖e^{λ y} ∑_i G_i^h u_{x_i}‖² ≤ C_G ‖e^{λ y} u‖²`, with `λ`-independent constant
`C_G = n² * (N * rteNormalizedMatrixGBound A d N)^2 * h⁻¹^2`.
This records the squared norm omitted in the print of `(5.2)`. -/
theorem norm_sq_carlemanWeightL2_sum_G_diffX_le {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (h lam : ℝ) (u : SemiDiscreteH10 N n m a b h) :
    ‖carlemanWeightL2 a b lam
        (∑ i : Fin n, rteMatrixMulL2 hm hA (rteNormalizedMatrixG n d N i)
          (continuousOn_rteNormalizedMatrixG i hn hd ha) (u.diffX i))‖ ^ 2 ≤
      ((n : ℝ) ^ 2 * ((N : ℝ) * rteNormalizedMatrixGBound A d N) ^ 2 * h⁻¹ ^ 2) *
        ‖carlemanWeightL2 a b lam u.value‖ ^ 2 := by
  let Gi : Fin n → SemiDiscreteL2 N n m a b →L[ℝ] SemiDiscreteL2 N n m a b := fun i ↦
    rteMatrixMulL2 hm hA (rteNormalizedMatrixG n d N i)
      (continuousOn_rteNormalizedMatrixG i hn hd ha)
  let w : Fin n → SemiDiscreteL2 N n m a b := fun i ↦ carlemanWeightL2 a b lam (u.diffX i)
  have hcomm :
      carlemanWeightL2 a b lam (∑ i : Fin n, Gi i (u.diffX i)) = ∑ i : Fin n, Gi i (w i) := by
    rw [map_sum]; exact sum_congr rfl fun i _ ↦ carlemanWeightL2_rteMatrixMulL2 hm hA lam _ _ _
  have htri : ‖∑ i : Fin n, Gi i (w i)‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖Gi i (w i)‖ ^ 2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ))
      fun i ↦ ‖Gi i (w i)‖
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs
  have hterm : ∀ i : Fin n, ‖Gi i (w i)‖ ^ 2 ≤ ((N : ℝ) * rteNormalizedMatrixGBound A d N) ^ 2 *
      (h⁻¹ ^ 2 * ‖carlemanWeightL2 a b lam u.value‖ ^ 2) := fun i ↦
    (norm_sq_rteMatrixMulL2_le_of_entry_bound hm hA (continuousOn_rteNormalizedMatrixG i hn hd ha)
      (fun _ hx k s ↦ abs_rteNormalizedMatrixG_le hn hd ha hx i k s) (w i)).trans
      (mul_le_mul_of_nonneg_left (norm_sq_carlemanWeightL2_diffX_le_same_weight u lam i)
        (sq_nonneg _))
  change ‖carlemanWeightL2 a b lam (∑ i : Fin n, Gi i (u.diffX i))‖ ^ 2 ≤ _
  rw [hcomm]
  calc ‖∑ i : Fin n, Gi i (w i)‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖Gi i (w i)‖ ^ 2 := htri
    _ ≤ (n : ℝ) * ∑ _i : Fin n, (((N : ℝ) * rteNormalizedMatrixGBound A d N) ^ 2 *
          (h⁻¹ ^ 2 * ‖carlemanWeightL2 a b lam u.value‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hterm i) (Nat.cast_nonneg n)
    _ = ((n : ℝ) ^ 2 * ((N : ℝ) * rteNormalizedMatrixGBound A d N) ^ 2 * h⁻¹ ^ 2) *
          ‖carlemanWeightL2 a b lam u.value‖ ^ 2 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Splitting lower bound `(5.3)` with `C_{3,1} = 2 / 3` using
`‖x + y‖² ≥ (2 / 3) ‖x‖² - 2 ‖y‖²`. -/
theorem norm_sq_carlemanWeightL2_normLinOp_ge_split {n m : ℕ} {A a b d : ℝ} {N : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 ≤ A) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) (h lam : ℝ)
    (u : SemiDiscreteH10 N n m a b h) :
    (2 / 3 : ℝ) * ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 -
        (2 * (n : ℝ) ^ 2 * ((N : ℝ) * rteNormalizedMatrixGBound A d N) ^ 2 * h⁻¹ ^ 2) *
          ‖carlemanWeightL2 a b lam u.value‖ ^ 2 ≤
      ‖carlemanWeightL2 a b lam
        (rteSemiDiscreteNormLinOpH10 n m A a b d N hm hn hA hd ha h u)‖ ^ 2 := by
  let x := carlemanWeightL2 a b lam u.derivY
  let y := carlemanWeightL2 a b lam
    (∑ i : Fin n, rteMatrixMulL2 hm hA (rteNormalizedMatrixG n d N i)
      (continuousOn_rteNormalizedMatrixG i hn hd ha) (u.diffX i))
  have hlin : carlemanWeightL2 a b lam
      (rteSemiDiscreteNormLinOpH10 n m A a b d N hm hn hA hd ha h u) = x + y := by
    rw [rteSemiDiscreteNormLinOpH10_apply, rteSemiDiscreteNormLinOp_apply,
      ← u.derivY_eq_semiDiscreteDerivY hm]
    simp_rw [← u.diffX_eq_semiDiscreteDiffX hm]; rw [map_add]
  have hcs : (2 / 3 : ℝ) * ‖x‖ ^ 2 - 2 * ‖y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
    have hnn : 0 ≤ ‖x + (3 : ℝ) • y‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hnn
    rw [norm_add_sq_real]; linarith
  have hy := norm_sq_carlemanWeightL2_sum_G_diffX_le hm hn hA hd ha h lam u
  rw [hlin]; linarith

/-- Explicit Carleman threshold `λ₀ = max 1 (√(24 * n² * (N * G_bound)² * h₀⁻²))` depending only on
`A, d, N, n, h₀`. -/
@[expose] def rteCarlemanThreshold (A d : ℝ) (N n : ℕ) (h0 : ℝ) : ℝ :=
  max 1 (Real.sqrt (24 * ((n : ℝ) ^ 2 * ((N : ℝ) * rteNormalizedMatrixGBound A d N) ^ 2 *
    h0⁻¹ ^ 2)))

theorem rteCarlemanThreshold_def (A d : ℝ) (N n : ℕ) (h0 : ℝ) :
    rteCarlemanThreshold A d N n h0 = max 1 (Real.sqrt
      (24 * ((n : ℝ) ^ 2 * ((N : ℝ) * rteNormalizedMatrixGBound A d N) ^ 2 * h0⁻¹ ^ 2))) := rfl
theorem one_le_rteCarlemanThreshold (A d : ℝ) (N n : ℕ) (h0 : ℝ) :
    1 ≤ rteCarlemanThreshold A d N n h0 := le_max_left 1 _
theorem rteCarlemanThreshold_pos (A d : ℝ) (N n : ℕ) (h0 : ℝ) :
    0 < rteCarlemanThreshold A d N n h0 := zero_lt_one.trans_le (one_le_rteCarlemanThreshold ..)

/-- **Theorem 4.1 (Carleman estimate `(4.8)` with corrected constant `1 / 4`)**:
for `a ≥ a₀`, `0 < h₀ ≤ h`, and `λ ≥ rteCarlemanThreshold A d N n h₀`,
`(1 / 4) (‖W_y^h e^{λ y}‖² + λ² ‖W^h e^{λ y}‖²) ≤ ‖(W_y^h + ∑ G_i^h W_{x_i}^h) e^{λ y}‖²`. -/
theorem carleman_normLinOp_ge {n m : ℕ} {A a b d h0 h lam : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 ≤ A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (hh0 : 0 < h0) (hh : h0 ≤ h) (hlam : rteCarlemanThreshold A d N n h0 ≤ lam)
    (u : SemiDiscreteH10 N n m a b h) :
    (1 / 4 : ℝ) * (‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 +
        lam ^ 2 * ‖carlemanWeightL2 a b lam u.value‖ ^ 2) ≤
      ‖carlemanWeightL2 a b lam
        (rteSemiDiscreteNormLinOpH10 n m A a b d N hm hn hA hd ha h u)‖ ^ 2 := by
  let Cg0 : ℝ := (n : ℝ) ^ 2 * ((N : ℝ) * rteNormalizedMatrixGBound A d N) ^ 2 * h0⁻¹ ^ 2
  have hh_inv : h⁻¹ ^ 2 ≤ h0⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (hh0.trans_le hh).le)
    ((inv_le_inv₀ (hh0.trans_le hh) hh0).mpr hh) 2
  have hlam_sq : 24 * Cg0 ≤ lam ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right 1 _).trans hlam) 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hCg_le : 2 * (n : ℝ) ^ 2 * ((N : ℝ) * rteNormalizedMatrixGBound A d N) ^ 2 * h⁻¹ ^ 2 ≤
      2 * Cg0 := by
    simpa [Cg0, mul_assoc] using mul_le_mul_of_nonneg_left hh_inv
      (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2 * ((N : ℝ) * rteNormalizedMatrixGBound A d N) ^ 2)
  have hhalf := half_norm_sq_carlemanWeightL2_derivY_add_le hm hab lam u
  have hsplit := norm_sq_carlemanWeightL2_normLinOp_ge_split hm hn hA hd ha h lam u
  have hval_nn : 0 ≤ ‖carlemanWeightL2 a b lam u.value‖ ^ 2 := sq_nonneg _
  have hder_nn : 0 ≤ ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 := sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right (show lam ^ 2 / 4 ≤ lam ^ 2 / 3 - 2 * Cg0 by linarith)
    hval_nn, mul_le_mul_of_nonneg_right hCg_le hval_nn]

/-- **Theorem 4.1 (`SemiDiscreteH1` form with zero boundary trace)**: equivalent statement for
`W : SemiDiscreteH1 N n m a b` satisfying `semiDiscreteTrace hm hab W = 0`. -/
theorem carleman_normLinOp_toH1_ge {n m : ℕ} {A a b d h0 h lam : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 ≤ A) (hab : a < b) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) (hh0 : 0 < h0) (hh : h0 ≤ h)
    (hlam : rteCarlemanThreshold A d N n h0 ≤ lam)
    {W : SemiDiscreteH1 N n m a b} (hW : semiDiscreteTrace hm hab W = 0) :
    (1 / 4 : ℝ) * (‖carlemanWeightL2 a b lam (semiDiscreteDerivY hm W)‖ ^ 2 +
        lam ^ 2 * ‖carlemanWeightL2 a b lam (semiDiscreteValue hm W)‖ ^ 2) ≤
      ‖carlemanWeightL2 a b lam
        (rteSemiDiscreteNormLinOp n m A a b d N hm hn hA hd ha h W)‖ ^ 2 := by
  obtain ⟨u, hu, _⟩ := SemiDiscreteH10.exists_unique_toH1_eq_of_trace_eq_zero hm hab h hW
  rw [← hu, ← u.derivY_eq_semiDiscreteDerivY hm, ← u.value_eq_semiDiscreteValue hm,
    ← rteSemiDiscreteNormLinOpH10_apply hm hn hA hd ha h u]
  exact carleman_normLinOp_ge hm hn hA hab hd ha hh0 hh hlam u

/-- When `m = 2`, every element `u : SemiDiscreteH10 N n 2 a b h` has identically zero centered
horizontal differences `u.diffX k = 0`. -/
theorem diffX_eq_zero_of_m_eq_two {N n : ℕ} {a b h : ℝ} (u : SemiDiscreteH10 N n 2 a b h)
    (k : Fin n) : u.diffX k = 0 := by
  apply PiLp.ext; intro j; apply PiLp.ext; intro s
  have hj0 : (j k : ℕ) = 0 := by have := (j k).isLt; omega
  have h1 : ¬ ((j k : ℕ) + 1 < 2 - 1) := by omega
  have h2 : ¬ (0 < (j k : ℕ)) := by omega
  change (2 * h)⁻¹ • ((if hj : (j k : ℕ) + 1 < 2 - 1 then
      W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) + 1, hj⟩) s :
        W1p volume (rteIntervalOpen a b) 2) else 0) -
    (if hj : 0 < (j k : ℕ) then
      W1p.value (u.toInterior (Function.update j k ⟨(j k : ℕ) - 1, by omega⟩) s :
        W1p volume (rteIntervalOpen a b) 2) else 0)) = 0
  rw [dite_eq_right h1, dite_eq_right h2, sub_zero, smul_zero]

private lemma exists_nonzero_semiDiscreteH10 {N n m : ℕ} {a b h : ℝ} (hm : 2 ≤ m)
    (hN : 1 ≤ N) (hab : a < b) : ∃ u : SemiDiscreteH10 N n m a b h, u.value ≠ 0 := by
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero (Omega := rteIntervalOpen a b) (mu := volume)
    (p := (2 : ℝ≥0∞)) (Set.nonempty_Ioo.mpr hab)
  let j₀ : InteriorGridIndex n m := fun _ ↦ ⟨0, by omega⟩
  let s₀ : Fin N := ⟨0, by omega⟩
  refine ⟨⟨fun j s ↦ if j = j₀ ∧ s = s₀ then w else 0⟩, fun hzero ↦ hw ?_⟩
  have hjs : (⟨fun j s ↦ if j = j₀ ∧ s = s₀ then w else 0⟩ :
      SemiDiscreteH10 N n m a b h).value j₀ s₀ = 0 := by rw [hzero]; rfl
  rw [SemiDiscreteH10.value_apply] at hjs; simpa using hjs

private lemma eq_zero_of_carlemanWeightL2_eq_zero {N n m : ℕ} {a b lam : ℝ}
    {Q : SemiDiscreteL2 N n m a b} (hzero : carlemanWeightL2 a b lam Q = 0) : Q = 0 := by
  apply PiLp.ext; intro j; apply PiLp.ext; intro s; apply Lp.ext
  have hcomp : carlemanWeightL2 a b lam Q j s = 0 := by rw [hzero]; rfl
  filter_upwards [carlemanWeightL2_apply_ae a b lam Q j s,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with y hy1 hy0
  have hy' : 0 = Real.exp (lam * y) * Q j s y := by rwa [hcomp, hy0] at hy1
  change (Q j s : ℝ → ℝ) y = ((0 : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) y
  rw [hy0]; exact (mul_eq_zero.mp hy'.symm).resolve_left (Real.exp_pos _).ne'

/-- **Counterexample to unit factor `1` when `G_i = 0` (or `W_{x_i}^h = 0`)**:
for any `n`, `1 ≤ N`, `2 ≤ m`, `a < b`, and `lam ≠ 0`, there exists `u : SemiDiscreteH10`
such that `‖W_y^h e^{λ y}‖² < ‖W_y^h e^{λ y}‖² + λ² ‖W^h e^{λ y}‖²`. -/
theorem carleman_derivY_unit_factor_false {N n m : ℕ} {a b h lam : ℝ} (hm : 2 ≤ m)
    (hN : 1 ≤ N) (hab : a < b) (hlam : lam ≠ 0) :
    ∃ u : SemiDiscreteH10 N n m a b h,
      ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 <
        ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 +
          lam ^ 2 * ‖carlemanWeightL2 a b lam u.value‖ ^ 2 := by
  obtain ⟨u, hu⟩ := exists_nonzero_semiDiscreteH10 (N := N) (n := n) (m := m) (h := h) hm hN hab
  have hval_ne : carlemanWeightL2 a b lam u.value ≠ 0 :=
    fun hzero ↦ hu (eq_zero_of_carlemanWeightL2_eq_zero hzero)
  exact ⟨u, lt_add_of_pos_right _ (mul_pos (sq_pos_of_ne_zero hlam)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hval_ne)))⟩

/-- **Counterexample to Theorem 4.1 (`(4.8)`) with unit factor `1`**:
when `m = 2` (which satisfies `m > 1` in Section 3.4), for EVERY `1 ≤ n`, `1 ≤ N`, `0 ≤ A`,
`0 < d`, `rteInvertibilityThreshold A d N ≤ a`, `a < b`, `h : ℝ`, and EVERY `λ ≠ 0`, there exists
`u : SemiDiscreteH10 N n 2 a b h` (hence `u.toH1 ∈ H_{N,0}^{1,h}`) strictly violating `(4.8)` with
constant `1`. -/
theorem not_carleman_normLinOp_unit_factor {n N : ℕ} {A a b d h lam : ℝ} (hn : 1 ≤ n)
    (hN : 1 ≤ N) (hA : 0 ≤ A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (hab : a < b) (hlam : lam ≠ 0) :
    ∃ u : SemiDiscreteH10 N n 2 a b h,
      ‖carlemanWeightL2 a b lam
          (rteSemiDiscreteNormLinOpH10 n 2 A a b d N (by norm_num) hn hA hd ha h u)‖ ^ 2 <
        ‖carlemanWeightL2 a b lam u.derivY‖ ^ 2 +
          lam ^ 2 * ‖carlemanWeightL2 a b lam u.value‖ ^ 2 := by
  obtain ⟨u, hu⟩ := carleman_derivY_unit_factor_false (N := N) (n := n) (m := 2) (h := h)
    (by norm_num) hN hab hlam
  refine ⟨u, ?_⟩
  have hlin :
      rteSemiDiscreteNormLinOpH10 n 2 A a b d N (by norm_num) hn hA hd ha h u = u.derivY := by
    rw [rteSemiDiscreteNormLinOpH10_apply, rteSemiDiscreteNormLinOp_apply,
      ← u.derivY_eq_semiDiscreteDerivY (by norm_num)]
    simp_rw [← u.diffX_eq_semiDiscreteDiffX (by norm_num), diffX_eq_zero_of_m_eq_two u, map_zero,
      sum_const_zero, add_zero]
  rw [hlin]; exact hu

/-! ### Section 6: Weighted Least-Squares Cost Functional $J_\lambda(W^h)$ (`(4.7)`) -/

/-- The Carleman-weighted least-squares cost functional `(4.7)`:
$J_\lambda(W^h) = \|(D_N^h W_y^h + \sum_{i=1}^n A_i^h W_{x_i}^h + F^h(W^h, \mathbf{x}^h))
e^{\lambda y}\|_{L_N^{2,h}}^2$. -/
@[expose] def rteCostFunctional (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h lam : ℝ) (W : SemiDiscreteH1 N n m a b) : ℝ :=
  ‖carlemanWeightL2 a b lam
    (rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W)‖ ^ 2

theorem rteCostFunctional_def (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h lam : ℝ) (W : SemiDiscreteH1 N n m a b) :
    rteCostFunctional n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W =
      ‖carlemanWeightL2 a b lam
        (rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W)‖ ^ 2 := rfl

/-- Nonnegativity of `rteCostFunctional`. -/
theorem rteCostFunctional_nonneg {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h lam : ℝ) (W : SemiDiscreteH1 N n m a b) :
    0 ≤ rteCostFunctional n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W := sq_nonneg _

/-- Exact PDE solution characterization: `J_λ(W^h) = 0` iff the semi-discrete residual vanishes. -/
theorem rteCostFunctional_eq_zero_iff {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h lam : ℝ) (W : SemiDiscreteH1 N n m a b) :
    rteCostFunctional n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W = 0 ↔
      rteSemiDiscreteResidual n m A a b d N hm hn hA ha hab hd μs hμ K hK h W = 0 := by
  rw [rteCostFunctional_def, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨eq_zero_of_carlemanWeightL2_eq_zero, fun hres ↦ by rw [hres, map_zero]⟩

/-- Corollary 4.1 lower bound on `rteCostFunctional` in terms of `rteSemiDiscreteNormResidual`. -/
theorem rteCostFunctional_ge_normResidual {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (hab : a < b) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h lam : ℝ) (W : SemiDiscreteH1 N n m a b) :
    (rtePrincipalInvBound A d N)⁻¹ ^ 2 *
        ‖carlemanWeightL2 a b lam
          (rteSemiDiscreteNormResidual n m A a b d N hm hn hA hab hd ha μs hμ K hK h W)‖ ^ 2 ≤
      rteCostFunctional n m A a b d N hm hn hA
        ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W :=
  corollary4_1_residual_carlemanL2 hm hn hA hab hd ha μs hμ K hK h lam W

end Papers.arxiv_2206_11675
