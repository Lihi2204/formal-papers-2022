module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cuevas, Javier Álvarez-Vizoso,
   Carlos Beltrán, Ignacio Santamaría, Vít Tuček, and Gunnar Peters, "Constellations on the Sphere
   with Efficient Encoding-Decoding for Noncoherent Communications", arXiv:2209.04172 (v1),
   https://arxiv.org/abs/2209.04172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2209_04172.Defs
public import Papers.arxiv_2209_04172.ThetaMatrix

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Norm.Transitivity
import Papers.arxiv_2209_04172.MappingTheta3
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

/-!
# Invariant Grassmannian Measure and Pushforward on `opUnitBall`

This module formalizes Section 3.4 (unitary Haar invariance and the pushforward core of
Corollary 1 `cor:integrales2`) of Cuevas, Álvarez-Vizoso, Beltrán, Santamaría, Tuček, and Peters,
*"Constellations on the Sphere with Efficient Encoding-Decoding for Noncoherent Communications"*
(`arXiv:2209.04172v1`), under standard Lean axioms:

1. **Unitary Haar measure on $\mathbb{G}(M, \mathbb{C}^T)$**: probability measure property,
   left $U(T)$-invariance, and uniqueness of the $U(T)$-invariant Borel probability measure via
   Fubini's theorem and transitivity of $U(T)$.
2. **Operator-norm unit ball volume and pushforward**: positivity and finiteness of the Lebesgue
   volume of $\mathbb{B}_{\mathrm{op}} \subset \mathbb{C}^{(T-M) \times M}$, continuity,
   measurability, and injectivity of `ballToGrassmannian` on $\mathbb{B}_{\mathrm{op}}$, and
   $U(T)$-invariance of the pushforward along `ballToGrassmannian` via Möbius transformations
   $\mathbf{A} \mapsto (\mathbf{U}_{21} + \mathbf{U}_{22}\mathbf{A})
   (\mathbf{U}_{11} + \mathbf{U}_{12}\mathbf{A})^{-1}$ and Jacobian cancellation off a
   polynomial null set (Corollary 1).

## Main declarations

* `isProbabilityMeasure_grassmannianHaarMeasure`, `map_smul_grassmannianHaarMeasure`,
  `eq_grassmannianHaarMeasure_of_smulInvariant`: probability property, left $U(T)$-invariance, and
  uniqueness of `grassmannianHaarMeasure`.
* `matrixLebesgueMeasure_opUnitBall_pos`, `matrixLebesgueMeasure_opUnitBall_lt_top`: positivity
  and finiteness of the Lebesgue measure of `opUnitBall q M`.
* `continuousOn_ballToGrassmannian`, `measurable_ballToGrassmannian`,
  `injOn_ballToGrassmannian`, `map_ballToGrassmannian_matrixLebesgueMeasure`,
  `map_smul_grassmannianVolumeMeasure`: regularity, pushforward, and $U(T)$-invariance of
  `grassmannianVolumeMeasure`.

## Source correspondence

* Section 3.4: `map_ballToGrassmannian_matrixLebesgueMeasure`,
  `map_smul_grassmannianVolumeMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Module Filter Matrix NormedSpace
open scoped Topology ENNReal NNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2209_04172

/-! ### 1. $U(T)$-Invariance and Uniqueness of `grassmannianHaarMeasure` -/

/-- For `M ≤ T`, `grassmannianHaarMeasure M T hMT` is a Borel probability measure on
$\mathbb{G}(M, \mathbb{C}^T)$. -/
theorem isProbabilityMeasure_grassmannianHaarMeasure (M T : ℕ) (hMT : M ≤ T) :
    IsProbabilityMeasure (grassmannianHaarMeasure M T hMT) := by
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin T) ℂ =>
      U • TauCeti.finiteGrassmannian.basePlane ℂ hMT) :=
    continuous_smul.comp (continuous_id.prodMk continuous_const)
  refine ⟨?_⟩
  rw [grassmannianHaarMeasure_def, Measure.map_apply hcont.measurable MeasurableSet.univ,
    Set.preimage_univ, ← TopologicalSpace.PositiveCompacts.coe_top, Measure.haarMeasure_self]

/-- Left $U(T)$-invariance of `grassmannianHaarMeasure M T hMT`. -/
theorem map_smul_grassmannianHaarMeasure (M T : ℕ) (hMT : M ≤ T)
    (U : Matrix.unitaryGroup (Fin T) ℂ) :
    (grassmannianHaarMeasure M T hMT).map (U • ·) = grassmannianHaarMeasure M T hMT := by
  rw [grassmannianHaarMeasure_def]
  set μ := Measure.haarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin T) ℂ))
  let φ : Matrix.unitaryGroup (Fin T) ℂ → TauCeti.finiteGrassmannian ℂ M T :=
    fun V => V • TauCeti.finiteGrassmannian.basePlane ℂ hMT
  have hφ : Continuous φ := continuous_smul.comp (continuous_id.prodMk continuous_const)
  have hsmul : Continuous (fun X : TauCeti.finiteGrassmannian ℂ M T => U • X) :=
    continuous_const_smul U
  rw [Measure.map_map hsmul.measurable hφ.measurable]
  have hcomp : ((fun X : TauCeti.finiteGrassmannian ℂ M T => U • X) ∘ φ) =
      φ ∘ (fun V => U * V) := by
    ext1 V
    exact (mul_smul U V (TauCeti.finiteGrassmannian.basePlane ℂ hMT)).symm
  rw [hcomp, ← Measure.map_map hφ.measurable (continuous_const_mul U).measurable,
    MeasureTheory.map_mul_left_eq_self μ U]

/-- Uniqueness of the $U(T)$-invariant Borel probability measure on
$\mathbb{G}(M, \mathbb{C}^T)$ for `M ≤ T`. -/
theorem eq_grassmannianHaarMeasure_of_smulInvariant (M T : ℕ) (hMT : M ≤ T)
    (ν : Measure (TauCeti.finiteGrassmannian ℂ M T)) [IsProbabilityMeasure ν]
    (hinv : ∀ U : Matrix.unitaryGroup (Fin T) ℂ, ν.map (U • ·) = ν) :
    ν = grassmannianHaarMeasure M T hMT := by
  set μ := Measure.haarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin T) ℂ))
  have hRinv : μ.IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  let act : Matrix.unitaryGroup (Fin T) ℂ × TauCeti.finiteGrassmannian ℂ M T →
      TauCeti.finiteGrassmannian ℂ M T := fun p => p.1 • p.2
  have hact : Continuous act := continuous_smul
  ext s hs
  have hpre : MeasurableSet (act ⁻¹' s) := hact.measurable hs
  have hL : ((μ.prod ν).map act) s = ν s := by
    rw [Measure.map_apply hact.measurable hs, Measure.prod_apply hpre]
    have hconst : (fun U : Matrix.unitaryGroup (Fin T) ℂ =>
        ν (Prod.mk U ⁻¹' (act ⁻¹' s))) = fun _ => ν s := by
      ext1 U
      have hpreU : Prod.mk U ⁻¹' (act ⁻¹' s) = (U • ·) ⁻¹' s := rfl
      rw [hpreU, ← Measure.map_apply (continuous_const_smul U).measurable hs, hinv U]
    rw [hconst, lintegral_const, ← TopologicalSpace.PositiveCompacts.coe_top,
      Measure.haarMeasure_self, mul_one]
  have hR : ((μ.prod ν).map act) s = grassmannianHaarMeasure M T hMT s := by
    rw [Measure.map_apply hact.measurable hs, Measure.prod_apply_symm hpre]
    have hconst : (fun X : TauCeti.finiteGrassmannian ℂ M T =>
        μ ((fun U => (U, X)) ⁻¹' (act ⁻¹' s))) =
        fun _ => grassmannianHaarMeasure M T hMT s := by
      ext1 X
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (Matrix.unitaryGroup (Fin T) ℂ)
        (TauCeti.finiteGrassmannian.basePlane ℂ hMT) X
      let φ : Matrix.unitaryGroup (Fin T) ℂ → TauCeti.finiteGrassmannian ℂ M T :=
        fun V => V • TauCeti.finiteGrassmannian.basePlane ℂ hMT
      have hφ : Continuous φ := continuous_smul.comp (continuous_id.prodMk continuous_const)
      have hpreX :
          ((fun U => (U, g • TauCeti.finiteGrassmannian.basePlane ℂ hMT)) ⁻¹' (act ⁻¹' s)) =
            (· * g) ⁻¹' (φ ⁻¹' s) := by
        ext U
        simp [act, φ, mul_smul]
      rw [hpreX, ← Measure.map_apply (continuous_mul_const g).measurable (hφ.measurable hs),
        MeasureTheory.map_mul_right_eq_self μ g, ← Measure.map_apply hφ.measurable hs,
        ← grassmannianHaarMeasure_def]
    rw [hconst, lintegral_const, measure_univ, mul_one]
  exact hL.symm.trans hR

/-! ### 2. Positivity and Finiteness of the Volume of `opUnitBall` -/

private lemma opUnitBall_eq_ball (q M : ℕ) :
    opUnitBall q M = Metric.ball (0 : Matrix (Fin q) (Fin M) ℂ) 1 := by
  ext W
  rw [mem_opUnitBall_iff, matOpNorm_eq_norm, Metric.mem_ball, dist_zero_right]

/-- The operator-norm unit ball in $\mathbb{C}^{q \times M}$ has strictly positive Lebesgue
measure. -/
theorem matrixLebesgueMeasure_opUnitBall_pos (q M : ℕ) :
    0 < matrixLebesgueMeasure q M (opUnitBall q M) := by
  have hHaar : Measure.IsAddHaarMeasure (matrixLebesgueMeasure q M) :=
    isAddHaarMeasure_matrixLebesgueMeasure q M
  rw [opUnitBall_eq_ball]
  exact Metric.measure_ball_pos (matrixLebesgueMeasure q M) 0 zero_lt_one

/-- The operator-norm unit ball in $\mathbb{C}^{q \times M}$ has finite Lebesgue measure. -/
theorem matrixLebesgueMeasure_opUnitBall_lt_top (q M : ℕ) :
    matrixLebesgueMeasure q M (opUnitBall q M) < ⊤ := by
  have hHaar : Measure.IsAddHaarMeasure (matrixLebesgueMeasure q M) :=
    isAddHaarMeasure_matrixLebesgueMeasure q M
  rw [opUnitBall_eq_ball]
  exact MeasureTheory.measure_ball_lt_top

/-! ### 3. Graph Coordinates, Unitary Möbius Action, and Polynomial Null Sets -/

private theorem colLinearIndependent (M T : ℕ) (hMT : M ≤ T)
    (A : Matrix (Fin (T - M)) (Fin M) ℂ) :
    LinearIndependent ℂ
      (fun k : Fin M => (blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A).col k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc ⟨i.1, lt_of_lt_of_le i.2 hMT⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, blockTopBottom_top, smul_eq_mul,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Pi.zero_apply] at hi
  exact hi

private def graphMatrix (M T : ℕ) (hMT : M ≤ T)
    (A : Matrix (Fin (T - M)) (Fin M) ℂ) : TauCeti.finiteGrassmannian ℂ M T :=
  TauCeti.finiteGrassmannian.frameSpan
    ⟨fun k => (blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A).col k,
      colLinearIndependent M T hMT A⟩

private theorem mem_graphMatrix_iff (M T : ℕ) (hMT : M ≤ T)
    (A : Matrix (Fin (T - M)) (Fin M) ℂ) (v : Fin T → ℂ) :
    v ∈ (graphMatrix M T hMT A : Submodule ℂ (Fin T → ℂ)) ↔
      ∀ j : Fin (T - M),
        v ⟨M + j.1, by omega⟩ = ∑ i : Fin M, A j i * v ⟨i.1, lt_of_lt_of_le i.2 hMT⟩ := by
  rw [graphMatrix, TauCeti.finiteGrassmannian.coe_frameSpan,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩ j
    have hc : ∀ i : Fin M,
        (∑ k : Fin M, c k • (blockTopBottom hMT 1 A).col k) ⟨i.1, lt_of_lt_of_le i.2 hMT⟩ =
          c i := fun i => by
      simp [Matrix.one_apply]
    simp_rw [hc]
    simp [mul_comm]
  · intro hv
    refine ⟨fun i => v ⟨i.1, lt_of_lt_of_le i.2 hMT⟩, ?_⟩
    ext t
    by_cases ht : t.1 < M
    · obtain ⟨i, hi⟩ : ∃ i : Fin M, t = ⟨i.1, lt_of_lt_of_le i.2 hMT⟩ := ⟨⟨t.1, ht⟩, rfl⟩
      rw [hi]
      simp [Matrix.one_apply]
    · obtain ⟨j, hj⟩ : ∃ j : Fin (T - M), t = ⟨M + j.1, by omega⟩ :=
        ⟨⟨t.1 - M, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [hj]
      simp [hv j, mul_comm]

private theorem graphMatrix_injective (M T : ℕ) (hMT : M ≤ T) :
    Function.Injective (graphMatrix M T hMT) := by
  intro A₁ A₂ h
  ext j k
  have hmem : (blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A₁).col k ∈
      (graphMatrix M T hMT A₂ : Submodule ℂ (Fin T → ℂ)) := by
    rw [← h, graphMatrix, TauCeti.finiteGrassmannian.coe_frameSpan]
    exact Submodule.subset_span (Set.mem_range_self k)
  have heq := (mem_graphMatrix_iff M T hMT A₂ _).1 hmem j
  simpa [Matrix.one_apply] using heq

private lemma blockTopBottom_mul_right {M T : ℕ} (hMT : M ≤ T)
    (P : Matrix (Fin M) (Fin M) ℂ) (Q : Matrix (Fin (T - M)) (Fin M) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) :
    blockTopBottom hMT P Q * R = blockTopBottom hMT (P * R) (Q * R) := by
  ext t k
  by_cases ht : t.1 < M
  · obtain ⟨i, hi⟩ : ∃ i : Fin M, t = ⟨i.1, lt_of_lt_of_le i.2 hMT⟩ := ⟨⟨t.1, ht⟩, rfl⟩
    rw [hi]
    simp only [Matrix.mul_apply, blockTopBottom_top]
  · obtain ⟨j, hj⟩ : ∃ j : Fin (T - M), t = ⟨M + j.1, by omega⟩ :=
      ⟨⟨t.1 - M, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [hj]
    simp only [Matrix.mul_apply, blockTopBottom_bottom]

private theorem ballToGrassmannian_thetaMatrix_eq (M T : ℕ) (hMT : M ≤ T)
    (A : Matrix (Fin (T - M)) (Fin M) ℂ) :
    ballToGrassmannian M T hMT (thetaMatrix A) = graphMatrix M T hMT A := by
  have hW : thetaMatrix A ∈ opUnitBall (T - M) M := thetaMatrix_mem_opUnitBall A
  rw [ballToGrassmannian_of_mem hMT hW]
  set R : Matrix (Fin M) (Fin M) ℂ :=
    matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) + Aᴴ * A) (-(1 / 2 : ℝ))
  have hR_eq :
      matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) - (thetaMatrix A)ᴴ * thetaMatrix A) (1 / 2 : ℝ) =
        R := by
    rw [matRpow_one_sub_conjTranspose_thetaMatrix_mul_self A (1 / 2 : ℝ)]
  have hblk :
      blockTopBottom hMT
          (matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) - (thetaMatrix A)ᴴ * thetaMatrix A) (1 / 2 : ℝ))
          (thetaMatrix A) =
        blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A * R := by
    rw [hR_eq, blockTopBottom_mul_right, Matrix.one_mul, ← thetaMatrix_def]
  apply Subtype.ext
  apply Submodule.eq_of_le_of_finrank_eq
  · have hEuc :
        (TauCeti.finiteGrassmannian.ofOrthonormalCols _
          (blockTopBottom_sqrt_conjTranspose_mul_self hMT hW)).toEuclidean ≤
          (graphMatrix M T hMT A).toEuclidean := by
      rw [TauCeti.finiteGrassmannian.toEuclidean_ofOrthonormalCols, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine TauCeti.finiteGrassmannian.mem_toEuclidean.2 ?_
      change (blockTopBottom hMT _ (thetaMatrix A)).col k ∈
        (graphMatrix M T hMT A : Submodule ℂ (Fin T → ℂ))
      rw [mem_graphMatrix_iff]
      intro j
      have hcol : ∀ t : Fin T,
          (blockTopBottom hMT
              (matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) - (thetaMatrix A)ᴴ * thetaMatrix A)
                (1 / 2 : ℝ))
              (thetaMatrix A)).col k t =
            (blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A * R) t k := fun t => by
        rw [← hblk]
        rfl
      simp_rw [hcol, blockTopBottom_mul_right, Matrix.one_mul, blockTopBottom_bottom,
        blockTopBottom_top, Matrix.mul_apply]
    intro v hv
    rw [← TauCeti.finiteGrassmannian.mem_toEuclidean]
    exact hEuc (TauCeti.finiteGrassmannian.mem_toEuclidean.2 hv)
  · exact (TauCeti.finiteGrassmannian.ofOrthonormalCols _ _).2.trans (graphMatrix M T hMT A).2.symm

private def blk11 {M T : ℕ} (hMT : M ≤ T) (X : Matrix (Fin T) (Fin T) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  fun i j => X ⟨i.1, lt_of_lt_of_le i.2 hMT⟩ ⟨j.1, lt_of_lt_of_le j.2 hMT⟩

private def blk12 {M T : ℕ} (hMT : M ≤ T) (X : Matrix (Fin T) (Fin T) ℂ) :
    Matrix (Fin M) (Fin (T - M)) ℂ :=
  fun i k => X ⟨i.1, lt_of_lt_of_le i.2 hMT⟩ ⟨M + k.1, by omega⟩

private def blk21 {M T : ℕ} (hMT : M ≤ T) (X : Matrix (Fin T) (Fin T) ℂ) :
    Matrix (Fin (T - M)) (Fin M) ℂ :=
  fun k j => X ⟨M + k.1, by omega⟩ ⟨j.1, lt_of_lt_of_le j.2 hMT⟩

private def blk22 {M T : ℕ} (hMT : M ≤ T) (X : Matrix (Fin T) (Fin T) ℂ) :
    Matrix (Fin (T - M)) (Fin (T - M)) ℂ :=
  fun k l => X ⟨M + k.1, by omega⟩ ⟨M + l.1, by omega⟩

private def mobiusDenom {M T : ℕ} (hMT : M ≤ T) (U : Matrix.unitaryGroup (Fin T) ℂ)
    (A : Matrix (Fin (T - M)) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  blk11 hMT U.1 + blk12 hMT U.1 * A

private def mobiusNumer {M T : ℕ} (hMT : M ≤ T) (U : Matrix.unitaryGroup (Fin T) ℂ)
    (A : Matrix (Fin (T - M)) (Fin M) ℂ) : Matrix (Fin (T - M)) (Fin M) ℂ :=
  blk21 hMT U.1 + blk22 hMT U.1 * A

private def mobius {M T : ℕ} (hMT : M ≤ T) (U : Matrix.unitaryGroup (Fin T) ℂ)
    (A : Matrix (Fin (T - M)) (Fin M) ℂ) : Matrix (Fin (T - M)) (Fin M) ℂ :=
  mobiusNumer hMT U A * (mobiusDenom hMT U A)⁻¹

private lemma mul_blockTopBottom {M T : ℕ} (hMT : M ≤ T) (X : Matrix (Fin T) (Fin T) ℂ)
    (P : Matrix (Fin M) (Fin M) ℂ) (Q : Matrix (Fin (T - M)) (Fin M) ℂ) :
    X * blockTopBottom hMT P Q =
      blockTopBottom hMT (blk11 hMT X * P + blk12 hMT X * Q)
        (blk21 hMT X * P + blk22 hMT X * Q) := by
  let e : Fin M ⊕ Fin (T - M) ≃ Fin T :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hMT))
  ext t k
  rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  have h1 : ∀ i : Fin M, e (Sum.inl i) = ⟨i.1, lt_of_lt_of_le i.2 hMT⟩ := fun _ => rfl
  have h2 : ∀ j : Fin (T - M), e (Sum.inr j) = ⟨M + j.1, by omega⟩ := fun _ => rfl
  simp_rw [h1, h2, blockTopBottom_top, blockTopBottom_bottom]
  by_cases ht : t.1 < M
  · obtain ⟨i, hi⟩ : ∃ i : Fin M, t = ⟨i.1, lt_of_lt_of_le i.2 hMT⟩ := ⟨⟨t.1, ht⟩, rfl⟩
    rw [hi, blockTopBottom_top]
    simp [blk11, blk12, Matrix.mul_apply, Matrix.add_apply]
  · obtain ⟨r, hr⟩ : ∃ r : Fin (T - M), t = ⟨M + r.1, by omega⟩ :=
      ⟨⟨t.1 - M, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [hr, blockTopBottom_bottom]
    simp [blk21, blk22, Matrix.mul_apply, Matrix.add_apply]

private lemma unitaryGroup_smul_graphMatrix {M T : ℕ} (hMT : M ≤ T)
    (U : Matrix.unitaryGroup (Fin T) ℂ) (A : Matrix (Fin (T - M)) (Fin M) ℂ)
    (hD : (mobiusDenom hMT U A).det ≠ 0) :
    U • graphMatrix M T hMT A = graphMatrix M T hMT (mobius hMT U A) := by
  apply Subtype.ext
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [TauCeti.finiteGrassmannian.coe_unitaryGroup_smul, graphMatrix,
      TauCeti.finiteGrassmannian.coe_frameSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    change (U.1 *ᵥ (blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A).col k) ∈
      (graphMatrix M T hMT (mobius hMT U A) : Submodule ℂ (Fin T → ℂ))
    rw [mem_graphMatrix_iff]
    intro j
    have hmul : U.1 * blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A =
        blockTopBottom hMT (mobiusDenom hMT U A) (mobiusNumer hMT U A) := by
      rw [mul_blockTopBottom, Matrix.mul_one, Matrix.mul_one]
      rfl
    have hcol : ∀ t : Fin T,
        (U.1 *ᵥ (blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A).col k) t =
          blockTopBottom hMT (mobiusDenom hMT U A) (mobiusNumer hMT U A) t k := fun t => by
      rw [← hmul, Matrix.mul_apply]
      rfl
    simp_rw [hcol, blockTopBottom_bottom, blockTopBottom_top]
    have hinv : mobius hMT U A * mobiusDenom hMT U A = mobiusNumer hMT U A := by
      rw [mobius, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hD), Matrix.mul_one]
    rw [← hinv, Matrix.mul_apply]
  · exact (U • graphMatrix M T hMT A).2.trans (graphMatrix M T hMT (mobius hMT U A)).2.symm

private lemma mobiusDenom_inv_mobius {M T : ℕ} (hMT : M ≤ T)
    (U : Matrix.unitaryGroup (Fin T) ℂ) (A : Matrix (Fin (T - M)) (Fin M) ℂ)
    (hD : (mobiusDenom hMT U A).det ≠ 0) :
    mobiusDenom hMT U⁻¹ (mobius hMT U A) = (mobiusDenom hMT U A)⁻¹ ∧
      mobius hMT U⁻¹ (mobius hMT U A) = A := by
  set D := mobiusDenom hMT U A
  set N := mobiusNumer hMT U A
  have huD : IsUnit D.det := Ne.isUnit hD
  have hUinv : (U⁻¹ : Matrix.unitaryGroup (Fin T) ℂ).1 * U.1 = 1 := by
    have h := congrArg Subtype.val (inv_mul_cancel U)
    exact h
  have h1 : U.1 * blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A =
      blockTopBottom hMT D N := by
    rw [mul_blockTopBottom, Matrix.mul_one, Matrix.mul_one]
    rfl
  have h2 : blockTopBottom hMT D N * D⁻¹ =
      blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) (mobius hMT U A) := by
    rw [blockTopBottom_mul_right, Matrix.mul_nonsing_inv _ huD]
    rfl
  have h3 : (U⁻¹ : Matrix.unitaryGroup (Fin T) ℂ).1 *
      blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) (mobius hMT U A) =
      blockTopBottom hMT D⁻¹ (A * D⁻¹) := by
    calc (U⁻¹ : Matrix.unitaryGroup (Fin T) ℂ).1 *
          blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) (mobius hMT U A)
        = (U⁻¹ : Matrix.unitaryGroup (Fin T) ℂ).1 * (blockTopBottom hMT D N * D⁻¹) := by rw [h2]
      _ = ((U⁻¹ : Matrix.unitaryGroup (Fin T) ℂ).1 * U.1) *
          (blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A * D⁻¹) := by
          rw [← h1, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A * D⁻¹ := by
          rw [hUinv, Matrix.one_mul]
      _ = blockTopBottom hMT D⁻¹ (A * D⁻¹) := by
          rw [blockTopBottom_mul_right, Matrix.one_mul]
  rw [mul_blockTopBottom, Matrix.mul_one, Matrix.mul_one] at h3
  have hden : mobiusDenom hMT U⁻¹ (mobius hMT U A) = D⁻¹ := by
    ext i j
    have := congrFun (congrFun h3 ⟨i.1, lt_of_lt_of_le i.2 hMT⟩) j
    simpa [mobiusDenom] using this
  have hnum : mobiusNumer hMT U⁻¹ (mobius hMT U A) = A * D⁻¹ := by
    ext k j
    have := congrFun (congrFun h3 ⟨M + k.1, by omega⟩) j
    simpa [mobiusNumer] using this
  refine ⟨hden, ?_⟩
  rw [mobius, hnum, hden, Matrix.nonsing_inv_nonsing_inv _ huD, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ huD, Matrix.mul_one]

private lemma image_mobius_domain {M T : ℕ} (hMT : M ≤ T) (U : Matrix.unitaryGroup (Fin T) ℂ) :
    mobius hMT U '' {A : Matrix (Fin (T - M)) (Fin M) ℂ | (mobiusDenom hMT U A).det ≠ 0} =
      {B : Matrix (Fin (T - M)) (Fin M) ℂ | (mobiusDenom hMT U⁻¹ B).det ≠ 0} := by
  ext B
  refine ⟨?_, fun hB => ?_⟩
  · rintro ⟨A, hA, rfl⟩
    rw [Set.mem_ofPred_eq, (mobiusDenom_inv_mobius hMT U A hA).1, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv']
    exact inv_ne_zero hA
  · refine ⟨mobius hMT U⁻¹ B, ?_, ?_⟩
    · have hden : mobiusDenom hMT U (mobius hMT U⁻¹ B) = (mobiusDenom hMT U⁻¹ B)⁻¹ := by
        simpa using (mobiusDenom_inv_mobius hMT U⁻¹ B hB).1
      rw [Set.mem_ofPred_eq, hden, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hB
    · simpa using (mobiusDenom_inv_mobius hMT U⁻¹ B hB).2

private lemma injOn_mobius_domain {M T : ℕ} (hMT : M ≤ T) (U : Matrix.unitaryGroup (Fin T) ℂ) :
    Set.InjOn (mobius hMT U)
      {A : Matrix (Fin (T - M)) (Fin M) ℂ | (mobiusDenom hMT U A).det ≠ 0} := by
  intro A₁ hA₁ A₂ hA₂ h
  have h1 := (mobiusDenom_inv_mobius hMT U A₁ hA₁).2
  have h2 := (mobiusDenom_inv_mobius hMT U A₂ hA₂).2
  rw [← h1, ← h2, h]

private lemma exists_det_mobiusDenom_ne_zero {M T : ℕ} (hMT : M ≤ T)
    (U : Matrix.unitaryGroup (Fin T) ℂ) :
    ∃ A : Matrix (Fin (T - M)) (Fin M) ℂ, (mobiusDenom hMT U A).det ≠ 0 := by
  classical
  let U₁₁ := blk11 hMT U.1
  let U₁₂ := blk12 hMT U.1
  have hU_mul : U₁₁ * U₁₁ᴴ + U₁₂ * U₁₂ᴴ = 1 := by
    have hUU : U.1 * U.1ᴴ = 1 := Unitary.mul_star_self_of_mem U.2
    let e : Fin M ⊕ Fin (T - M) ≃ Fin T :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hMT))
    ext i j
    have hij := congrFun (congrFun hUU ⟨i.1, lt_of_lt_of_le i.2 hMT⟩)
      ⟨j.1, lt_of_lt_of_le j.2 hMT⟩
    rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type] at hij
    have h1 : ∀ k : Fin M, e (Sum.inl k) = ⟨k.1, lt_of_lt_of_le k.2 hMT⟩ := fun _ => rfl
    have h2 : ∀ k : Fin (T - M), e (Sum.inr k) = ⟨M + k.1, by omega⟩ := fun _ => rfl
    simp_rw [h1, h2] at hij
    simpa [U₁₁, U₁₂, blk11, blk12, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.ext_iff] using hij
  let W : Submodule ℂ (Fin M → ℂ) := LinearMap.range U₁₂.mulVecLin
  let π := W.mkQ
  let v : Fin M → (Fin M → ℂ) := fun k => U₁₁.col k
  have hv_mul : ∀ x : Fin M → ℂ, U₁₁ *ᵥ x = ∑ k : Fin M, x k • v k := fun x => by
    ext i
    simp [v, Matrix.mulVec, dotProduct, mul_comm]
  have hspan_top : Submodule.span ℂ (Set.range (π ∘ v)) = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective W q
    have hy : y = (∑ k : Fin M, (U₁₁ᴴ *ᵥ y) k • v k) + U₁₂ *ᵥ (U₁₂ᴴ *ᵥ y) := by
      calc y = (1 : Matrix (Fin M) (Fin M) ℂ) *ᵥ y := (Matrix.one_mulVec y).symm
        _ = (U₁₁ * U₁₁ᴴ + U₁₂ * U₁₂ᴴ) *ᵥ y := by rw [hU_mul]
        _ = U₁₁ *ᵥ (U₁₁ᴴ *ᵥ y) + U₁₂ *ᵥ (U₁₂ᴴ *ᵥ y) := by
          rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (∑ k : Fin M, (U₁₁ᴴ *ᵥ y) k • v k) + U₁₂ *ᵥ (U₁₂ᴴ *ᵥ y) := by rw [hv_mul]
    have hmk0 : π (U₁₂ *ᵥ (U₁₂ᴴ *ᵥ y)) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).2 ⟨U₁₂ᴴ *ᵥ y, rfl⟩
    change π y ∈ Submodule.span ℂ (Set.range (π ∘ v))
    rw [hy, map_add, hmk0, add_zero, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨s, a, hainj, hsp, hli⟩ := exists_linearIndependent' ℂ (π ∘ v)
  have : Fintype s := Fintype.ofInjective a hainj
  let S : Finset (Fin M) := Finset.univ.image a
  let eS : s ≃ S :=
    { toFun := fun j => ⟨a j, Finset.mem_image_of_mem a (Finset.mem_univ j)⟩
      invFun := fun i => (Finset.mem_image.1 i.2).choose
      left_inv := fun j =>
        hainj (Finset.mem_image.1 (Finset.mem_image_of_mem a (Finset.mem_univ j))).choose_spec.2
      right_inv := fun i => Subtype.ext (Finset.mem_image.1 i.2).choose_spec.2 }
  have hli_S : LinearIndependent ℂ (fun i : S => π (v i.1)) := by
    have hcomp : (fun i : S => π (v i.1)) = ((π ∘ v) ∘ a) ∘ eS.symm := by
      ext1 i
      simp only [Function.comp_apply, eS]
      exact congrArg (π ∘ v) (Finset.mem_image.1 i.2).choose_spec.2.symm
    rw [hcomp]
    exact hli.comp eS.symm eS.symm.injective
  have hsp_S : Submodule.span ℂ (Set.range fun i : S => π (v i.1)) = ⊤ := by
    have hr : (Set.range fun i : S => π (v i.1)) = Set.range ((π ∘ v) ∘ a) := by
      ext x
      simp only [Set.mem_range, Function.comp_apply, Subtype.exists, S, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨a j, ⟨j, rfl⟩, rfl⟩
    rw [hr, hsp, hspan_top]
  let bQ : Module.Basis S ℂ ((Fin M → ℂ) ⧸ W) := Module.Basis.mk hli_S (by rw [hsp_S])
  have hcardQ : Module.finrank ℂ ((Fin M → ℂ) ⧸ W) = Fintype.card S :=
    Module.finrank_eq_card_basis bQ
  have hcard_tot : Fintype.card S + Module.finrank ℂ W = Fintype.card (Fin M) := by
    have h := Submodule.finrank_quotient_add_finrank W
    rw [hcardQ, Module.finrank_fin_fun] at h
    simpa [Fintype.card_fin] using h
  have hcard_compl : Fintype.card {k : Fin M // k ∉ S} = Module.finrank ℂ W := by
    rw [Fintype.card_subtype_compl]
    omega
  let bW : Module.Basis {k : Fin M // k ∉ S} ℂ W :=
    (Module.finBasis ℂ W).reindex (Fintype.equivFinOfCardEq hcard_compl).symm
  let c : Fin M → S → ℂ := fun k i => bQ.repr (π (v k)) i
  have hc_ker : ∀ k : Fin M, v k - ∑ i : S, c k i • v i.1 ∈ W := by
    intro k
    rw [← Submodule.ker_mkQ W, LinearMap.mem_ker, map_sub, map_sum]
    simp_rw [map_smul]
    have hrepr : (∑ i : S, c k i • π (v i.1)) = π (v k) := by
      have h := bQ.sum_repr (π (v k))
      simpa [c, bQ] using h
    rw [hrepr, sub_self]
  let u : Fin M → W := fun k =>
    if hk : k ∈ S then 0 else bW ⟨k, hk⟩ - ⟨v k - ∑ i : S, c k i • v i.1, hc_ker k⟩
  have hli_tot : LinearIndependent ℂ (fun k : Fin M => v k + (u k : Fin M → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    let coeff : S → ℂ := fun i =>
      ∑ k : Fin M, if h : (i.1 : Fin M) = k then α k else if k ∈ S then 0 else α k * c k i
    have hsplit : ∀ k : Fin M,
        α k • (v k + (u k : Fin M → ℂ)) =
          (if hk : k ∈ S then 0 else α k • ((bW ⟨k, hk⟩ : W) : Fin M → ℂ)) +
            ∑ i : S, (if h : (i.1 : Fin M) = k then α k else if k ∈ S then 0 else α k * c k i) •
              v i.1 := by
      intro k
      by_cases hk : k ∈ S
      · have hsum : (∑ i : S, (if h : (i.1 : Fin M) = k then α k else 0) • v i.1) = α k • v k := by
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro i _ hi
            have hne : (i.1 : Fin M) ≠ k := fun h => hi (Subtype.ext h)
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        have hsum' :
            (∑ i : S, (if h : (i.1 : Fin M) = k then α k else if k ∈ S then 0 else α k * c k i) •
              v i.1) = α k • v k := by
          simpa only [hk, ↓reduceIte] using hsum
        rw [dite_eq_left hk, zero_add, hsum']
        simp [u, hk]
      · have hu_eq : v k + ((u k : W) : Fin M → ℂ) =
            ((bW ⟨k, hk⟩ : W) : Fin M → ℂ) + ∑ i : S, c k i • v i.1 := by
          simp only [u, hk, ↓reduceDIte, Submodule.coe_sub]
          abel
        rw [dite_eq_right hk, hu_eq, smul_add, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : (i.1 : Fin M) ≠ k := fun h => hk (h ▸ i.2)
        simp [hne, hk, smul_smul]
    have hsum_tot :
        (∑ k : Fin M, if hk : k ∈ S then 0 else α k • ((bW ⟨k, hk⟩ : W) : Fin M → ℂ)) +
          ∑ i : S, coeff i • v i.1 = 0 := by
      simp_rw [hsplit, Finset.sum_add_distrib] at hα
      have hcomm :
          (∑ i : S, coeff i • v i.1) =
            ∑ k : Fin M, ∑ i : S,
              (if h : (i.1 : Fin M) = k then α k
                else if k ∈ S then 0 else α k * c k i) • v i.1 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_smul]
      rw [hcomm]
      exact hα
    have hπ : (∑ i : S, coeff i • π (v i.1)) = 0 := by
      have hmap := congrArg π hsum_tot
      have hkill : π (∑ k : Fin M,
          if hk : k ∈ S then 0 else α k • ((bW ⟨k, hk⟩ : W) : Fin M → ℂ)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k ∈ S
        · simp [hk]
        · have hbW0 : π ((bW ⟨k, hk⟩ : W) : Fin M → ℂ) = 0 :=
            (Submodule.Quotient.mk_eq_zero W).2 (bW ⟨k, hk⟩).2
          rw [dite_eq_right hk, map_smul, hbW0, smul_zero]
      rw [map_add, hkill, zero_add, map_sum] at hmap
      simpa only [map_smul, map_zero] using hmap
    have hcoeff0 : ∀ i : S, coeff i = 0 := Fintype.linearIndependent_iff.1 hli_S coeff hπ
    have hW_sum :
        (∑ k : Fin M, if hk : k ∈ S then 0 else α k • ((bW ⟨k, hk⟩ : W) : Fin M → ℂ)) = 0 := by
      have hzero : (∑ i : S, coeff i • v i.1) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hcoeff0 i, zero_smul]
      rwa [hzero, add_zero] at hsum_tot
    have hW_sub : (∑ k : Fin M, if hk : k ∈ S then 0 else α k • bW ⟨k, hk⟩) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hW_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ S <;> simp [hk]
    have hα_compl : ∀ k (hk : k ∉ S), α k = 0 := by
      have hW_bij : (∑ k : {k : Fin M // k ∉ S}, α k.1 • bW k) = 0 := by
        rw [← hW_sub]
        let fW : Fin M → W := fun k => if hk : k ∈ S then 0 else α k • bW ⟨k, hk⟩
        have hstep1 : (∑ k : {k : Fin M // k ∉ S}, α k.1 • bW k) =
            ∑ k ∈ Finset.univ.filter (· ∉ S), fW k := by
          have hsub : (∑ k : {k : Fin M // k ∉ S}, fW k.1) =
              ∑ k ∈ Finset.univ.filter (· ∉ S), fW k := by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
              (Finset.sum_subtype (Finset.univ.filter (· ∉ S))
                (p := (· ∉ S)) (fun x => by simp) fW).symm
          rw [← hsub]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [fW, k.2]
        rw [hstep1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ S <;> simp [fW, hk]
      have hlin := Fintype.linearIndependent_iff.1 bW.linearIndependent _ hW_bij
      exact fun k hk => hlin ⟨k, hk⟩
    intro k
    by_cases hk : k ∈ S
    · have hci := hcoeff0 ⟨k, hk⟩
      have hterm0 : ∀ m : Fin M,
          (if h : (⟨k, hk⟩ : S).1 = m then α m else if m ∈ S then 0 else α m * c m ⟨k, hk⟩) =
            if k = m then α m else 0 := fun m => by
        by_cases hm : m ∈ S
        · simp [hm]
        · have hne : k ≠ m := fun h => hm (h ▸ hk)
          simp [hne, hm, hα_compl m hm]
      simp only [coeff] at hci
      simp_rw [hterm0] at hci
      simpa using hci
    · exact hα_compl k hk
  have hu_mem : ∀ k : Fin M, ∃ a_col : Fin (T - M) → ℂ, U₁₂ *ᵥ a_col = (u k : Fin M → ℂ) :=
    fun k => (u k).2
  choose a_col ha_col using hu_mem
  let A : Matrix (Fin (T - M)) (Fin M) ℂ := fun j k => a_col k j
  refine ⟨A, ?_⟩
  have hcols : (fun k : Fin M => (mobiusDenom hMT U A).col k) =
      fun k : Fin M => v k + (u k : Fin M → ℂ) := by
    ext k i
    have hmul : (U₁₂ * A) i k = (U₁₂ *ᵥ a_col k) i := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    change U₁₁ i k + (U₁₂ * A) i k = v k i + (u k : Fin M → ℂ) i
    rw [hmul, ha_col k]
    rfl
  have hli_cols : LinearIndependent ℂ (fun k : Fin M => (mobiusDenom hMT U A).col k) := by
    rw [hcols]
    exact hli_tot
  exact (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_col_iff_isUnit.1 hli_cols) |>.ne_zero

private def IsCoordPoly (D : ℕ) : ∀ {N : ℕ}, ((Fin N → ℂ) → ℂ) → Prop
  | _, f => ∀ (x : Fin _ → ℂ) (i : Fin _),
      ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧ ∀ z : ℂ, f (Function.update x i z) = p.eval z

private lemma pi_volume_eq_zero_of_isCoordPoly {D N : ℕ} {f : (Fin N → ℂ) → ℂ}
    (hf_poly : IsCoordPoly D f) (hf_meas : MeasurableSet {x | f x = 0})
    (hf_ne : ∃ x₀, f x₀ ≠ 0) :
    (Measure.pi fun _ : Fin N => (volume : Measure ℂ)) {x | f x = 0} = 0 := by
  induction N with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := hf_ne
    have hempty : {x : Fin 0 → ℂ | f x = 0} = ∅ := by
      ext x
      simp [Subsingleton.elim x x₀, hx₀]
    rw [hempty, measure_empty]
  | succ N ih =>
    let μN : Measure (Fin N → ℂ) := Measure.pi fun _ : Fin N => (volume : Measure ℂ)
    let μN1 : Measure (Fin (N + 1) → ℂ) := Measure.pi fun _ : Fin (N + 1) => (volume : Measure ℂ)
    let e : (Fin (N + 1) → ℂ) ≃ᵐ ℂ × (Fin N → ℂ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
    have he_mp : MeasurePreserving e μN1 (volume.prod μN) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => (volume : Measure ℂ)) 0
    have he_symm : ∀ (z : ℂ) (y : Fin N → ℂ), e.symm (z, y) = Fin.cons z y :=
      fun z y => MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons z y
    obtain ⟨x₀, hx₀⟩ := hf_ne
    rcases heq : e x₀ with ⟨z₀, y₀⟩
    have hx₀' : f (Fin.cons z₀ y₀) ≠ 0 := by
      have h := congrArg e.symm heq
      rw [e.symm_apply_apply, he_symm] at h
      rwa [← h]
    have hcons_upd : ∀ (z : ℂ) (y : Fin N → ℂ),
        Fin.cons (α := fun _ : Fin (N + 1) => ℂ) z y =
          Function.update (Fin.cons (α := fun _ : Fin (N + 1) => ℂ) 0 y) 0 z := by
      intro z y
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    obtain ⟨p₀, hp₀_deg, hp₀_eval⟩ := hf_poly (Fin.cons 0 y₀) 0
    have hp₀_ne : p₀ ≠ 0 := by
      intro h0
      have h1 := hp₀_eval z₀
      rw [← hcons_upd, h0, Polynomial.eval_zero] at h1
      exact hx₀' h1
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (D + 1), p₀.eval (k₀ : ℂ) ≠ 0 := by
      by_contra! hzero
      let s : Finset ℂ := Finset.univ.image (fun k : Fin (D + 1) => (k : ℂ))
      have hcard : s.card = D + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (Nat.cast_injective h)),
          Finset.card_fin]
      have hsub : s ⊆ p₀.roots.toFinset := by
        intro r hr
        rw [Finset.mem_image] at hr
        obtain ⟨k, _, rfl⟩ := hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp₀_ne]
        exact hzero k
      have hle : D + 1 ≤ p₀.roots.card := by
        rw [← hcard]
        exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
      have hdeg := Polynomial.card_roots' p₀
      omega
    have hk₀_ne : f (Fin.cons (k₀ : ℂ) y₀) ≠ 0 := by
      rw [hcons_upd, hp₀_eval]
      exact hk₀
    let g : (Fin N → ℂ) → ℂ := fun y => f (Fin.cons (k₀ : ℂ) y)
    have hg_poly : IsCoordPoly D g := by
      intro y i
      obtain ⟨p, hp_deg, hp_eval⟩ := hf_poly (Fin.cons (k₀ : ℂ) y) i.succ
      refine ⟨p, hp_deg, fun z => ?_⟩
      have hcu : Fin.cons (α := fun _ : Fin (N + 1) => ℂ) (k₀ : ℂ) (Function.update y i z) =
          Function.update (Fin.cons (α := fun _ : Fin (N + 1) => ℂ) (k₀ : ℂ) y) i.succ z := by
        ext t
        refine Fin.cases ?_ (fun j => ?_) t
        · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        · by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
      change f (Fin.cons (k₀ : ℂ) (Function.update y i z)) = p.eval z
      rw [hcu]
      exact hp_eval z
    have hcons_cont : Continuous (fun y : Fin N → ℂ =>
        Fin.cons (α := fun _ : Fin (N + 1) => ℂ) (k₀ : ℂ) y) := by
      refine continuous_pi fun i => ?_
      refine Fin.cases continuous_const (fun j => continuous_apply j) i
    have hg_meas : MeasurableSet {y | g y = 0} := hf_meas.preimage hcons_cont.measurable
    have hg_null : μN {y | g y = 0} = 0 := ih hg_poly hg_meas ⟨y₀, hk₀_ne⟩
    have hpre_eq : e.symm ⁻¹' {x | f x = 0} = {p : ℂ × (Fin N → ℂ) | f (Fin.cons p.1 p.2) = 0} := by
      ext ⟨z, y⟩; simp [he_symm]
    rw [← he_mp.symm.measure_preimage hf_meas.nullMeasurableSet, hpre_eq]
    have hmeasS : MeasurableSet {p : ℂ × (Fin N → ℂ) | f (Fin.cons p.1 p.2) = 0} := by
      rw [← hpre_eq]; exact e.symm.measurable hf_meas
    rw [Measure.prod_apply_symm hmeasS]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [compl_mem_ae_iff.2 hg_null] with y hy
    change (volume : Measure ℂ) {z : ℂ | f (Fin.cons z y) = 0} = 0
    have hy_ne : f (Fin.cons (k₀ : ℂ) y) ≠ 0 := hy
    obtain ⟨py, _, hpy_eval⟩ := hf_poly (Fin.cons 0 y) 0
    have hpy_ne : py ≠ 0 := by
      intro h0
      have h1 := hpy_eval (k₀ : ℂ)
      rw [← hcons_upd, h0, Polynomial.eval_zero] at h1
      exact hy_ne h1
    have hsub : {z : ℂ | f (Fin.cons z y) = 0} ⊆ (py.roots.toFinset : Set ℂ) := by
      intro z hz
      rw [Set.mem_ofPred_eq, hcons_upd, hpy_eval] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpy_ne]
      exact hz
    exact measure_mono_null hsub (py.roots.toFinset.finite_toSet.measure_zero volume)

private lemma measure_det_mobiusDenom_eq_zero {M T : ℕ} (hMT : M ≤ T)
    (U : Matrix.unitaryGroup (Fin T) ℂ) :
    matrixLebesgueMeasure (T - M) M
      {A : Matrix (Fin (T - M)) (Fin M) ℂ | (mobiusDenom hMT U A).det = 0} = 0 := by
  let q := T - M
  let eSig : (i : Fin q) × Fin M ≃ Fin (q * M) :=
    (Equiv.sigmaEquivProd (Fin q) (Fin M)).trans finProdFinEquiv
  let e1 : (Fin (q * M) → ℂ) ≃ᵐ ((i : Fin q) × Fin M → ℂ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℂ) eSig.symm
  let e2 : ((i : Fin q) × Fin M → ℂ) ≃ᵐ (Fin q → Fin M → ℂ) :=
    MeasurableEquiv.piCurry (fun _ _ => ℂ)
  let e3 : (Fin q → Fin M → ℂ) ≃ᵐ Matrix (Fin q) (Fin M) ℂ :=
    Matrix.ofMeasurableEquiv (Fin q) (Fin M) ℂ
  let e : (Fin (q * M) → ℂ) ≃ᵐ Matrix (Fin q) (Fin M) ℂ := (e1.trans e2).trans e3
  have he_mp : MeasurePreserving e
      (Measure.pi fun _ : Fin (q * M) => (volume : Measure ℂ))
      (matrixLebesgueMeasure q M) := by
    have h1 := MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure ℂ)) eSig.symm
    have h2 : MeasurePreserving e2
        (Measure.pi fun _ : (i : Fin q) × Fin M => (volume : Measure ℂ))
        (volume : Measure (Fin q → Fin M → ℂ)) := by
      rw [MeasureTheory.volume_pi]
      exact TauCeti.measurePreserving_piCurry (fun _ _ => (volume : Measure ℂ))
    have h3 : MeasurePreserving e3 (volume : Measure (Fin q → Fin M → ℂ))
        (matrixLebesgueMeasure q M) := by
      have hvol : (volume : Measure (Matrix (Fin q) (Fin M) ℂ)) = matrixLebesgueMeasure q M := by
        rw [matrixLebesgueMeasure_def]; exact Measure.map_id
      rw [← hvol]
      exact Matrix.volume_preserving_ofMeasurableEquiv (Fin q) (Fin M) ℂ
    exact (h3.comp h2).comp h1
  have he_apply : ∀ (x : Fin (q * M) → ℂ) (i : Fin q) (j : Fin M),
      e x i j = x (eSig ⟨i, j⟩) := fun x i j => by
    change e3 (e2 (e1 x)) i j = x (eSig ⟨i, j⟩)
    rw [Matrix.ofMeasurableEquiv_apply, Matrix.of_apply, MeasurableEquiv.piCurry_apply]
    change Equiv.piCongrLeft (fun _ : (i : Fin q) × Fin M => ℂ) eSig.symm x ⟨i, j⟩ =
      x (eSig ⟨i, j⟩)
    have h := Equiv.piCongrLeft_apply_apply (fun _ : (i : Fin q) × Fin M => ℂ) eSig.symm x
      (eSig ⟨i, j⟩)
    simpa [eSig.symm_apply_apply] using h
  let f : (Fin (q * M) → ℂ) → ℂ := fun x => (mobiusDenom hMT U (e x)).det
  have hf_poly : IsCoordPoly M f := by
    intro x idx
    rcases hidx_eq : eSig.symm idx with ⟨i₀, j₀⟩
    have hidx : idx = eSig ⟨i₀, j₀⟩ := by rw [← hidx_eq, eSig.apply_symm_apply]
    let A₀ : Matrix (Fin q) (Fin M) ℂ := e x
    let A_zero : Matrix (Fin q) (Fin M) ℂ :=
      Matrix.of fun i j => if i = i₀ ∧ j = j₀ then 0 else A₀ i j
    let B : Matrix (Fin M) (Fin M) ℂ := blk11 hMT U.1 + blk12 hMT U.1 * A_zero
    let C : Matrix (Fin M) (Fin M) ℂ := blk12 hMT U.1 * Matrix.single i₀ j₀ (1 : ℂ)
    have hupd : ∀ z : ℂ, mobiusDenom hMT U (e (Function.update x idx z)) = B + z • C := by
      intro z
      have he_upd : e (Function.update x idx z) =
          A_zero + z • Matrix.single i₀ j₀ (1 : ℂ) := by
        ext i j
        rw [he_apply]
        by_cases hij : i = i₀ ∧ j = j₀
        · rcases hij with ⟨rfl, rfl⟩; simp [A_zero, hidx]
        · have hne : eSig ⟨i, j⟩ ≠ idx := by
            intro h
            have hs : (⟨i, j⟩ : (i : Fin q) × Fin M) = ⟨i₀, j₀⟩ := eSig.injective (h.trans hidx)
            exact hij ⟨(Sigma.mk.inj hs).1, eq_of_heq (Sigma.mk.inj hs).2⟩
          have hne' : ¬(i₀ = i ∧ j₀ = j) := fun h => hij ⟨h.1.symm, h.2.symm⟩
          rw [Function.update_of_ne hne]
          simp [A_zero, A₀, he_apply, hij, hne']
      rw [mobiusDenom, he_upd, Matrix.mul_add, Matrix.mul_smul, ← add_assoc]
    let P : Matrix (Fin M) (Fin M) (Polynomial ℂ) :=
      Matrix.of fun r c => Polynomial.C (B r c) + Polynomial.X * Polynomial.C (C r c)
    refine ⟨P.det, ?_, fun z => ?_⟩
    · rw [Matrix.det_apply]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
      have hprod : (∏ i : Fin M, P (σ i) i).natDegree ≤ ∑ _ : Fin M, 1 := by
        refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_mul_le).trans (by simp)
      have hsign_le : (Equiv.Perm.sign σ • ∏ i : Fin M, P (σ i) i).natDegree ≤
          (∏ i : Fin M, P (σ i) i).natDegree := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      exact hsign_le.trans (by simpa using hprod)
    · have hP : P.map (Polynomial.evalRingHom z) = B + z • C := by
        ext r c
        change (Polynomial.C (B r c) + Polynomial.X * Polynomial.C (C r c)).eval z =
          B r c + z * C r c
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_C]
      change (mobiusDenom hMT U (e (Function.update x idx z))).det = P.det.eval z
      rw [hupd z, ← hP]
      exact (RingHom.map_det (Polynomial.evalRingHom z) P).symm
  have hmul_cont : Continuous (fun A : Matrix (Fin q) (Fin M) ℂ => mobiusDenom hMT U A) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [mobiusDenom, Matrix.add_apply, Matrix.mul_apply]; fun_prop
  have hf_cont : Continuous f := by
    have he_cont : Continuous e := continuous_pi fun i => continuous_pi fun j => by
      simp_rw [he_apply]; exact continuous_apply (eSig ⟨i, j⟩)
    exact Continuous.matrix_det (hmul_cont.comp he_cont)
  have hf_meas : MeasurableSet {x | f x = 0} := (isClosed_eq hf_cont continuous_const).measurableSet
  obtain ⟨A₀, hA₀⟩ := exists_det_mobiusDenom_ne_zero hMT U
  have hf_ne : ∃ x₀, f x₀ ≠ 0 := ⟨e.symm A₀, by simpa [f] using hA₀⟩
  have hzero := pi_volume_eq_zero_of_isCoordPoly hf_poly hf_meas hf_ne
  have hpre : e ⁻¹' {A : Matrix (Fin q) (Fin M) ℂ | (mobiusDenom hMT U A).det = 0} =
      {x | f x = 0} := rfl
  rw [← he_mp.measure_preimage, hpre]
  · exact hzero
  · exact (isClosed_eq (Continuous.matrix_det hmul_cont)
      continuous_const).measurableSet.nullMeasurableSet

/-! ### 4. Fréchet Derivative and Jacobian Cancellation for `mobius` -/

private def mulLeftRightCLM {m q M n : ℕ} (P : Matrix (Fin m) (Fin q) ℂ)
    (Q : Matrix (Fin M) (Fin n) ℂ) :
    Matrix (Fin q) (Fin M) ℂ →L[ℂ] Matrix (Fin m) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => P * H * Q
      map_add' := fun H₁ H₂ => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c H => by simp [Matrix.mul_smul, Matrix.smul_mul] }

private def matMulCLM {m q M : ℕ} :
    Matrix (Fin m) (Fin q) ℂ →L[ℂ] Matrix (Fin q) (Fin M) ℂ →L[ℂ]
      Matrix (Fin m) (Fin M) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A =>
        LinearMap.toContinuousLinearMap
          { toFun := fun B => A * B
            map_add' := Matrix.mul_add A
            map_smul' := fun c B => Matrix.mul_smul A c B }
      map_add' := fun A₁ A₂ => by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A => by ext B i j; simp [Matrix.smul_mul] }

private lemma det_mulLeftRightCLM {q M : ℕ} (P : Matrix (Fin q) (Fin q) ℂ)
    (Q : Matrix (Fin M) (Fin M) ℂ) :
    ((mulLeftRightCLM P Q : Matrix (Fin q) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin q) (Fin M) ℂ)).det =
      P.det ^ M * Q.det ^ q := by
  classical
  let mulL : Matrix (Fin q) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin q) (Fin M) ℂ :=
    { toFun := fun H => P * H
      map_add' := Matrix.mul_add P
      map_smul' := fun c H => Matrix.mul_smul P c H }
  let mulR : Matrix (Fin q) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin q) (Fin M) ℂ :=
    { toFun := fun H => H * Q
      map_add' := fun H₁ H₂ => Matrix.add_mul H₁ H₂ Q
      map_smul' := fun c H => Matrix.smul_mul c H Q }
  have hcomp : (mulLeftRightCLM P Q : Matrix (Fin q) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin q) (Fin M) ℂ) =
      mulL ∘ₗ mulR := by
    ext H i j; change (P * H * Q) i j = (P * (H * Q)) i j; rw [Matrix.mul_assoc]
  rw [hcomp, LinearMap.det_comp]
  let bL := Matrix.stdBasis ℂ (Fin q) (Fin M)
  have hrepr : ∀ (X : Matrix (Fin q) (Fin M) ℂ) (i : Fin q) (j : Fin M),
      bL.repr X (i, j) = X i j := fun X i j => by
    have hX : X = ∑ p : Fin q × Fin M, X p.1 p.2 • bL p := by
      ext r c
      rw [Matrix.sum_apply, Fintype.sum_prod_type]
      simp [bL, Matrix.stdBasis_eq_single, Matrix.single_apply, ite_and]
    conv_lhs => rw [hX]
    rw [← Finsupp.lapply_apply (R := ℂ) (i, j), map_sum, map_sum]
    simp [Finsupp.lapply_apply, bL.repr_self, Finsupp.single_apply]
  have hmatL : LinearMap.toMatrix bL bL mulL = Matrix.blockDiagonal (fun _ : Fin M => P) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [LinearMap.toMatrix_apply, Matrix.blockDiagonal_apply, hrepr]
    simp only [bL, mulL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.stdBasis_eq_single,
      Matrix.mul_apply]
    by_cases hj : j₁ = j₂
    · subst hj; simp [Matrix.single_apply]
    · simp [Ne.symm hj, hj]
  have hdetL : mulL.det = P.det ^ M := by
    rw [← LinearMap.det_toMatrix bL, hmatL, Matrix.det_blockDiagonal]; simp
  let bR := bL.reindex (Equiv.prodComm (Fin q) (Fin M))
  have hreprR : ∀ (X : Matrix (Fin q) (Fin M) ℂ) (j : Fin M) (i : Fin q),
      bR.repr X (j, i) = X i j := fun X j i => by
    rw [Module.Basis.repr_reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap_prod_mk, hrepr]
  have hmatR : LinearMap.toMatrix bR bR mulR = Matrix.blockDiagonal (fun _ : Fin q => Qᵀ) := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    rw [LinearMap.toMatrix_apply, Matrix.blockDiagonal_apply, hreprR]
    simp only [bR, mulR, LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.reindex_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, bL, Matrix.stdBasis_eq_single,
      Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hi : i₁ = i₂
    · subst hi; simp [Matrix.single_apply]
    · simp [Ne.symm hi, hi]
  have hdetR : mulR.det = Q.det ^ q := by
    rw [← LinearMap.det_toMatrix bR, hmatR, Matrix.det_blockDiagonal]; simp
  rw [hdetL, hdetR]

private lemma hasFDerivAt_matrixInv {M : ℕ} {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.det ≠ 0) :
    HasFDerivAt (fun X : Matrix (Fin M) (Fin M) ℂ => X⁻¹) (-mulLeftRightCLM D⁻¹ D⁻¹) D := by
  let u : (Matrix (Fin M) (Fin M) ℂ)ˣ := ((Matrix.isUnit_iff_isUnit_det D).2 (Ne.isUnit hD)).unit
  have hu_eq : (u : Matrix (Fin M) (Fin M) ℂ) = D := rfl
  have hu_inv : (↑u⁻¹ : Matrix (Fin M) (Fin M) ℂ) = D⁻¹ := Matrix.coe_units_inv u
  have hring : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin M) (Fin M) ℂ) D⁻¹ D⁻¹) D := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℂ) u
    rwa [hu_eq, hu_inv] at h
  have hopen : IsOpen {X : Matrix (Fin M) (Fin M) ℂ | X.det ≠ 0} :=
    (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const).isOpen_compl
  have hev : (fun X : Matrix (Fin M) (Fin M) ℂ => X⁻¹) =ᶠ[𝓝 D] Ring.inverse := by
    filter_upwards [hopen.mem_nhds hD] with X hX
    let v : (Matrix (Fin M) (Fin M) ℂ)ˣ := ((Matrix.isUnit_iff_isUnit_det X).2 (Ne.isUnit hX)).unit
    have hv_eq : (v : Matrix (Fin M) (Fin M) ℂ) = X := rfl
    have hv_inv : (↑v⁻¹ : Matrix (Fin M) (Fin M) ℂ) = X⁻¹ := Matrix.coe_units_inv v
    rw [← hv_eq, Ring.inverse_unit]
    exact hv_inv.symm
  have hderiv_eq :
      (-ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin M) (Fin M) ℂ) D⁻¹ D⁻¹) =
        -mulLeftRightCLM D⁻¹ D⁻¹ := by
    ext H i j; rfl
  rw [← hderiv_eq]
  exact hring.congr_of_eventuallyEq hev

private lemma hasFDerivAt_mobius {M T : ℕ} (hMT : M ≤ T) (U : Matrix.unitaryGroup (Fin T) ℂ)
    {A : Matrix (Fin (T - M)) (Fin M) ℂ} (hD : (mobiusDenom hMT U A).det ≠ 0) :
    HasFDerivAt (mobius hMT U)
      ((mulLeftRightCLM (blk22 hMT U.1 - mobius hMT U A * blk12 hMT U.1)
        (mobiusDenom hMT U A)⁻¹).restrictScalars ℝ) A := by
  let U₁₁ := blk11 hMT U.1
  let U₁₂ := blk12 hMT U.1
  let U₂₁ := blk21 hMT U.1
  let U₂₂ := blk22 hMT U.1
  let L₁₂ : Matrix (Fin (T - M)) (Fin M) ℂ →L[ℂ] Matrix (Fin M) (Fin M) ℂ :=
    mulLeftRightCLM U₁₂ 1
  let L₂₂ : Matrix (Fin (T - M)) (Fin M) ℂ →L[ℂ] Matrix (Fin (T - M)) (Fin M) ℂ :=
    mulLeftRightCLM U₂₂ 1
  have hden_eq : mobiusDenom hMT U = fun X => U₁₁ + L₁₂ X := by
    ext X i j; simp [mobiusDenom, U₁₁, U₁₂, L₁₂, mulLeftRightCLM]
  have hnum_eq : mobiusNumer hMT U = fun X => U₂₁ + L₂₂ X := by
    ext X i j; simp [mobiusNumer, U₂₁, U₂₂, L₂₂, mulLeftRightCLM]
  have hden : HasFDerivAt (mobiusDenom hMT U) L₁₂ A := by
    rw [hden_eq]; exact L₁₂.hasFDerivAt.const_add U₁₁
  have hnum : HasFDerivAt (mobiusNumer hMT U) L₂₂ A := by
    rw [hnum_eq]; exact L₂₂.hasFDerivAt.const_add U₂₁
  have hinv : HasFDerivAt (fun X => (mobiusDenom hMT U X)⁻¹)
      ((-mulLeftRightCLM (mobiusDenom hMT U A)⁻¹ (mobiusDenom hMT U A)⁻¹).comp L₁₂) A :=
    (hasFDerivAt_matrixInv hD).comp A hden
  have hprod := (matMulCLM.hasFDerivAt.comp A hnum).clm_apply hinv
  have hmob_eq : (fun y => ((⇑matMulCLM ∘ mobiusNumer hMT U) y) (mobiusDenom hMT U y)⁻¹) =
      mobius hMT U := by ext X i j; rfl
  rw [hmob_eq] at hprod
  have hlin : (((⇑matMulCLM ∘ mobiusNumer hMT U) A).comp
        ((-mulLeftRightCLM (mobiusDenom hMT U A)⁻¹ (mobiusDenom hMT U A)⁻¹).comp L₁₂) +
      (matMulCLM.comp L₂₂).flip (mobiusDenom hMT U A)⁻¹) =
      mulLeftRightCLM (U₂₂ - mobius hMT U A * U₁₂) (mobiusDenom hMT U A)⁻¹ := by
    apply ContinuousLinearMap.ext
    intro H
    simp only [add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply, neg_apply,
      ContinuousLinearMap.flip_apply, matMulCLM, mulLeftRightCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, L₁₂, L₂₂,
      Matrix.mul_one, mobius, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  rw [hlin] at hprod
  exact hprod.restrictScalars ℝ

private lemma det_schur_mobius {M T : ℕ} (hMT : M ≤ T) (U : Matrix.unitaryGroup (Fin T) ℂ)
    {A : Matrix (Fin (T - M)) (Fin M) ℂ} (hD : (mobiusDenom hMT U A).det ≠ 0) :
    ‖(blk22 hMT U.1 - mobius hMT U A * blk12 hMT U.1).det‖ = ‖(mobiusDenom hMT U A).det‖⁻¹ := by
  let D := mobiusDenom hMT U A
  let N := mobiusNumer hMT U A
  let B := mobius hMT U A
  have huD : IsUnit D.det := Ne.isUnit hD
  have hinv_eq : N * D⁻¹ = B := rfl
  let e : Fin M ⊕ Fin (T - M) ≃ Fin T :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hMT))
  have hU_blocks :
      Matrix.reindex e.symm e.symm U.1 =
        Matrix.fromBlocks (blk11 hMT U.1) (blk12 hMT U.1) (blk21 hMT U.1) (blk22 hMT U.1) := by
    ext (i | k) (j | l) <;> rfl
  have hprod_blocks :
      Matrix.fromBlocks (blk11 hMT U.1) (blk12 hMT U.1) (blk21 hMT U.1) (blk22 hMT U.1) *
        Matrix.fromBlocks (1 : Matrix (Fin M) (Fin M) ℂ) 0 A 1 =
        Matrix.fromBlocks D (blk12 hMT U.1) N (blk22 hMT U.1) := by
    rw [Matrix.fromBlocks_multiply]
    simp [D, N, mobiusDenom, mobiusNumer]
  have hdet1 : (Matrix.fromBlocks (1 : Matrix (Fin M) (Fin M) ℂ) 0 A 1).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let invD : Invertible D := Matrix.invertibleOfIsUnitDet D huD
  have hschur : (Matrix.fromBlocks D (blk12 hMT U.1) N (blk22 hMT U.1)).det =
      D.det * (blk22 hMT U.1 - B * blk12 hMT U.1).det := by
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hinv_eq]
  have hdet_eq : (Matrix.reindex e.symm e.symm U.1).det =
      D.det * (blk22 hMT U.1 - B * blk12 hMT U.1).det := by
    have h := congrArg Matrix.det hprod_blocks
    rw [← hU_blocks, Matrix.det_mul, hdet1, mul_one, hschur] at h
    exact h
  have hU_norm : ‖U.1.det‖ = 1 := by
    have hmem : star U.1.det * U.1.det = 1 :=
      Unitary.star_mul_self_of_mem (Matrix.det_of_mem_unitary U.2)
    rw [Complex.star_def, Complex.conj_mul'] at hmem
    have hsq : ‖U.1.det‖ ^ 2 = 1 ^ 2 := by
      have hre := congrArg Complex.re hmem
      simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
      simpa only [one_pow] using hre
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  have hnorm_eq : ‖D.det‖ * ‖(blk22 hMT U.1 - B * blk12 hMT U.1).det‖ = 1 := by
    rw [← norm_mul, ← hdet_eq, Matrix.det_reindex_self]
    exact hU_norm
  exact eq_inv_of_mul_eq_one_right hnorm_eq

private lemma gram_det_mobius {M T : ℕ} (hMT : M ≤ T) (U : Matrix.unitaryGroup (Fin T) ℂ)
    {A : Matrix (Fin (T - M)) (Fin M) ℂ} (hD : (mobiusDenom hMT U A).det ≠ 0) :
    (1 + Aᴴ * A).det.re =
      ‖(mobiusDenom hMT U A).det‖ ^ 2 * (1 + (mobius hMT U A)ᴴ * mobius hMT U A).det.re := by
  let D := mobiusDenom hMT U A
  let B := mobius hMT U A
  have huD : IsUnit D.det := Ne.isUnit hD
  have hUU : U.1ᴴ * U.1 = 1 := Unitary.star_mul_self_of_mem U.2
  have hX_gram : ∀ Y : Matrix (Fin (T - M)) (Fin M) ℂ,
      (blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) Y)ᴴ *
        blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) Y = 1 + Yᴴ * Y := by
    intro Y
    let e : Fin M ⊕ Fin (T - M) ≃ Fin T :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hMT))
    ext i j
    rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h1 : ∀ k : Fin M, e (Sum.inl k) = ⟨k.1, lt_of_lt_of_le k.2 hMT⟩ := fun _ => rfl
    have h2 : ∀ k : Fin (T - M), e (Sum.inr k) = ⟨M + k.1, by omega⟩ := fun _ => rfl
    simp_rw [Matrix.conjTranspose_apply, h1, h2, blockTopBottom_top, blockTopBottom_bottom]
    simp [Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, eq_comm]
  have hUX : U.1 * blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A =
      blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) B * D := by
    rw [mul_blockTopBottom, blockTopBottom_mul_right]
    simp only [Matrix.mul_one, Matrix.one_mul]
    congr 1
    simp [D, B, mobius, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huD]
    rfl
  have hgram : 1 + Aᴴ * A = Dᴴ * (1 + Bᴴ * B) * D := by
    calc 1 + Aᴴ * A
        = (blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A)ᴴ *
            blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A := (hX_gram A).symm
      _ = (blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A)ᴴ * (U.1ᴴ * U.1) *
            blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A := by
          rw [hUU, Matrix.mul_one]
      _ = (U.1 * blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A)ᴴ *
            (U.1 * blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) A) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) B * D)ᴴ *
            (blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) B * D) := by
          rw [hUX]
      _ = Dᴴ * ((blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) B)ᴴ *
            blockTopBottom hMT (1 : Matrix (Fin M) (Fin M) ℂ) B) * D := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Dᴴ * (1 + Bᴴ * B) * D := by rw [hX_gram B]
  have hdetC : (1 + Aᴴ * A).det =
      ((‖D.det‖ ^ 2 : ℝ) : ℂ) * (1 + Bᴴ * B).det := by
    calc (1 + Aᴴ * A).det
        = (starRingEnd ℂ) D.det * (1 + Bᴴ * B).det * D.det := by
          rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def]
      _ = ((starRingEnd ℂ) D.det * D.det) * (1 + Bᴴ * B).det := by ring
      _ = ((‖D.det‖ ^ 2 : ℝ) : ℂ) * (1 + Bᴴ * B).det := by
          rw [Complex.conj_mul', Complex.ofReal_pow]
  have hre := congrArg Complex.re hdetC
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hre

private lemma jacobian_cancellation_mobius {M T : ℕ} (hMT : M ≤ T)
    (U : Matrix.unitaryGroup (Fin T) ℂ) {A : Matrix (Fin (T - M)) (Fin M) ℂ}
    (hD : (mobiusDenom hMT U A).det ≠ 0) :
    |((mulLeftRightCLM (blk22 hMT U.1 - mobius hMT U A * blk12 hMT U.1)
          (mobiusDenom hMT U A)⁻¹).restrictScalars ℝ).det| *
        (((1 + (mobius hMT U A)ᴴ * mobius hMT U A).det.re) ^ (-(T : ℝ))) =
      ((1 + Aᴴ * A).det.re) ^ (-(T : ℝ)) := by
  let D := mobiusDenom hMT U A
  let B := mobius hMT U A
  let P := blk22 hMT U.1 - B * blk12 hMT U.1
  let Q := D⁻¹
  have hdetR :
      |((mulLeftRightCLM P Q).restrictScalars ℝ).det| =
        ‖P.det ^ (M : ℕ) * Q.det ^ (T - M : ℕ)‖ ^ 2 := by
    have h := LinearMap.det_restrictScalars_eq_normSq
      (mulLeftRightCLM P Q :
        Matrix (Fin (T - M)) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin (T - M)) (Fin M) ℂ)
    have hlin : (((mulLeftRightCLM P Q).restrictScalars ℝ :
        Matrix (Fin (T - M)) (Fin M) ℂ →ₗ[ℝ] Matrix (Fin (T - M)) (Fin M) ℂ)) =
        (mulLeftRightCLM P Q :
          Matrix (Fin (T - M)) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin (T - M)) (Fin M) ℂ).restrictScalars ℝ :=
      rfl
    rw [ContinuousLinearMap.det, hlin, h, det_mulLeftRightCLM, Complex.normSq_eq_norm_sq,
      abs_of_nonneg (sq_nonneg _)]
  have hPnorm : ‖P.det‖ = ‖D.det‖⁻¹ := det_schur_mobius hMT U hD
  have hQnorm : ‖Q.det‖ = ‖D.det‖⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv]
  have hjac_eq : |((mulLeftRightCLM P Q).restrictScalars ℝ).det| =
      (‖D.det‖ ^ 2) ^ (-(T : ℝ)) := by
    rw [hdetR, norm_mul, norm_pow, norm_pow, hPnorm, hQnorm, ← pow_add,
      Nat.add_sub_cancel' hMT, ← pow_mul, mul_comm T 2, pow_mul, inv_pow,
      Real.rpow_neg (sq_nonneg _), Real.rpow_natCast, inv_pow]
  have hgram := gram_det_mobius hMT U hD
  have hposA : 0 < (1 + Aᴴ * A).det.re :=
    (RCLike.pos_iff.1 (posDef_one_add_conjTranspose_mul_self A).det_pos).1
  have hDpos : 0 < ‖D.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hD)
  have hB_rpow :
      ((1 + Bᴴ * B).det.re) ^ (-(T : ℝ)) =
        ((1 + Aᴴ * A).det.re) ^ (-(T : ℝ)) * (‖D.det‖ ^ 2) ^ (T : ℝ) := by
    have hBeq : (1 + Bᴴ * B).det.re = (1 + Aᴴ * A).det.re * (‖D.det‖ ^ 2)⁻¹ := by
      rw [hgram, mul_comm (‖D.det‖ ^ 2), mul_assoc, mul_inv_cancel₀ hDpos.ne', mul_one]
    rw [hBeq, Real.mul_rpow hposA.le (inv_nonneg.2 hDpos.le),
      Real.inv_rpow hDpos.le, Real.rpow_neg hDpos.le, inv_inv]
  rw [hjac_eq, hB_rpow, mul_left_comm, ← Real.rpow_add hDpos, neg_add_cancel, Real.rpow_zero,
    mul_one]

/-! ### 5. Measure-Preserving Pushforward and Integrals for `ballToGrassmannian` -/

private lemma measurable_of_continuousOn_open_const {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {U : Set α} (hU : IsOpen U) {f : α → β} {c : β}
    (hf : ContinuousOn f U) (hc : ∀ x ∉ U, f x = c) : Measurable f := by
  refine measurable_of_isOpen fun V hV => ?_
  by_cases hcV : c ∈ V
  · have hpre : f ⁻¹' V = (U ∩ f ⁻¹' V) ∪ Uᶜ := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx, hc, hcV]
    rw [hpre]
    exact (hf.isOpen_inter_preimage hU hV).measurableSet.union hU.isClosed_compl.measurableSet
  · have hpre : f ⁻¹' V = U ∩ f ⁻¹' V := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx, hc, hcV]
    rw [hpre]
    exact (hf.isOpen_inter_preimage hU hV).measurableSet

/-- Continuity of `ballToGrassmannian M T hMT` on `opUnitBall (T - M) M`. -/
theorem continuousOn_ballToGrassmannian (M T : ℕ) (hMT : M ≤ T) :
    ContinuousOn (ballToGrassmannian M T hMT) (opUnitBall (T - M) M) := by
  let S : Matrix (Fin (T - M)) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ :=
    fun W => matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W) (1 / 2 : ℝ)
  have hS : ContinuousOn S (opUnitBall (T - M) M) := by
    have hrpow : ContinuousOn (fun P : Matrix (Fin M) (Fin M) ℂ => matRpow P (1 / 2 : ℝ))
        {P | P.PosDef} :=
      (Matrix.contDiffOn_rpow (1 / 2 : ℝ) (k := (⊤ : ℕ∞))).continuousOn
    have hmul_cont : Continuous (fun W : Matrix (Fin (T - M)) (Fin M) ℂ => Wᴴ * W) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      fun_prop
    have hsub : Continuous (fun W : Matrix (Fin (T - M)) (Fin M) ℂ =>
        (1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W) :=
      continuous_const.sub hmul_cont
    exact hrpow.comp hsub.continuousOn fun W hW => posDef_one_sub_conjTranspose_mul_self hW
  let F : Matrix (Fin (T - M)) (Fin M) ℂ → Fin M → Fin T → ℂ :=
    fun W j => (blockTopBottom hMT (S W) W).col j
  have hF : ContinuousOn F (opUnitBall (T - M) M) := by
    refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun t => ?_
    by_cases ht : t.1 < M
    · obtain ⟨i, hi⟩ : ∃ i : Fin M, t = ⟨i.1, lt_of_lt_of_le i.2 hMT⟩ := ⟨⟨t.1, ht⟩, rfl⟩
      have heq : (fun W => F W j t) = fun W => S W i j := by
        ext1 W
        simp [F, hi]
      rw [heq]
      exact (continuous_apply j |>.comp (continuous_apply i)).continuousOn.comp hS
        (Set.mapsTo_univ _ _)
    · obtain ⟨k, hk⟩ : ∃ k : Fin (T - M), t = ⟨M + k.1, by omega⟩ :=
        ⟨⟨t.1 - M, by omega⟩, Fin.ext (by simp; omega)⟩
      have heq : (fun W => F W j t) = fun W => W k j := by
        ext1 W
        simp [F, hk]
      rw [heq]
      exact (continuous_apply j |>.comp (continuous_apply k)).continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  let g : opUnitBall (T - M) M → TauCeti.finiteFullRankFrame ℂ M T :=
    fun W => TauCeti.finiteOrthonormalFrame.toFullRankFrame
      ⟨F W.1, TauCeti.finiteGrassmannian.orthonormal_col_of_conjTranspose_mul_self
        (blockTopBottom_sqrt_conjTranspose_mul_self hMT W.2)⟩
  have hg : Continuous g :=
    TauCeti.finiteOrthonormalFrame.continuous_toFullRankFrame.comp
      (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hF) _)
  exact (TauCeti.finiteGrassmannian.continuous_frameSpan.comp hg).congr fun W =>
    (ballToGrassmannian_of_mem hMT W.2).symm

/-- Measurability of `ballToGrassmannian M T hMT`. -/
theorem measurable_ballToGrassmannian (M T : ℕ) (hMT : M ≤ T) :
    Measurable (ballToGrassmannian M T hMT) :=
  measurable_of_continuousOn_open_const (isOpen_opUnitBall (T - M) M)
    (continuousOn_ballToGrassmannian M T hMT)
    (c := TauCeti.finiteGrassmannian.basePlane ℂ hMT)
    fun _ hW => ballToGrassmannian_of_notMem hMT hW

/-- Injectivity of `ballToGrassmannian M T hMT` on `opUnitBall (T - M) M`. -/
theorem injOn_ballToGrassmannian (M T : ℕ) (hMT : M ≤ T) :
    Set.InjOn (ballToGrassmannian M T hMT) (opUnitBall (T - M) M) := by
  intro W₁ hW₁ W₂ hW₂ h
  rw [← thetaMatrix_thetaMatrixInv hW₁, ← thetaMatrix_thetaMatrixInv hW₂] at h ⊢
  rw [ballToGrassmannian_thetaMatrix_eq, ballToGrassmannian_thetaMatrix_eq] at h
  exact congrArg thetaMatrix (graphMatrix_injective M T hMT h)

private lemma isOpen_mobiusDomain {M T : ℕ} (hMT : M ≤ T) (U : Matrix.unitaryGroup (Fin T) ℂ) :
    IsOpen {A : Matrix (Fin (T - M)) (Fin M) ℂ | (mobiusDenom hMT U A).det ≠ 0} := by
  have hfun : mobiusDenom hMT U =
      fun A => blk11 hMT U.1 +
        (mulLeftRightCLM (blk12 hMT U.1) (1 : Matrix (Fin M) (Fin M) ℂ)).restrictScalars ℝ A := by
    ext A i j
    simp [mobiusDenom, mulLeftRightCLM]
  have hcont : Continuous
      (fun A : Matrix (Fin (T - M)) (Fin M) ℂ => (mobiusDenom hMT U A).det) := by
    refine Continuous.matrix_det ?_
    rw [hfun]
    exact continuous_const.add
      ((mulLeftRightCLM (blk12 hMT U.1)
        (1 : Matrix (Fin M) (Fin M) ℂ)).restrictScalars ℝ).continuous
  exact (isClosed_eq hcont continuous_const).isOpen_compl

private lemma measure_compl_mobiusDomain_eq_zero {M T : ℕ} (hMT : M ≤ T)
    (U : Matrix.unitaryGroup (Fin T) ℂ) :
    matrixLebesgueMeasure (T - M) M
      {A : Matrix (Fin (T - M)) (Fin M) ℂ | (mobiusDenom hMT U A).det ≠ 0}ᶜ = 0 := by
  have hcompl :
      {A : Matrix (Fin (T - M)) (Fin M) ℂ | (mobiusDenom hMT U A).det ≠ 0}ᶜ =
        {A | (mobiusDenom hMT U A).det = 0} := by
    ext A
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  rw [hcompl]
  exact measure_det_mobiusDenom_eq_zero hMT U

private def mobiusTotal {M T : ℕ} (hMT : M ≤ T) (U : Matrix.unitaryGroup (Fin T) ℂ)
    (A : Matrix (Fin (T - M)) (Fin M) ℂ) : Matrix (Fin (T - M)) (Fin M) ℂ :=
  if (mobiusDenom hMT U A).det = 0 then 0 else mobius hMT U A

private lemma measurable_mobiusTotal {M T : ℕ} (hMT : M ≤ T)
    (U : Matrix.unitaryGroup (Fin T) ℂ) : Measurable (mobiusTotal hMT U) := by
  refine measurable_of_continuousOn_open_const (isOpen_mobiusDomain hMT U) ?_ (c := 0) ?_
  · have hcontOn : ContinuousOn (mobius hMT U)
        {A : Matrix (Fin (T - M)) (Fin M) ℂ | (mobiusDenom hMT U A).det ≠ 0} := fun A hA =>
      (hasFDerivAt_mobius hMT U hA).continuousAt.continuousWithinAt
    refine hcontOn.congr fun A hA => ?_
    have hA' : (mobiusDenom hMT U A).det ≠ 0 := hA
    simp [mobiusTotal, hA']
  · intro A hA
    have h0 : (mobiusDenom hMT U A).det = 0 := not_not.1 hA
    simp [mobiusTotal, h0]

private lemma mobius_ae_eq_mobiusTotal {M T : ℕ} (hMT : M ≤ T)
    (U : Matrix.unitaryGroup (Fin T) ℂ) :
    mobius hMT U =ᵐ[matrixLebesgueMeasure (T - M) M] mobiusTotal hMT U := by
  filter_upwards [compl_mem_ae_iff.2 (measure_compl_mobiusDomain_eq_zero hMT U)] with A hA
  have hA' : (mobiusDenom hMT U A).det ≠ 0 := not_not.1 hA
  simp [mobiusTotal, hA']

private lemma map_mobius_weighted {M T : ℕ} (hMT : M ≤ T) (U : Matrix.unitaryGroup (Fin T) ℂ) :
    ((matrixLebesgueMeasure (T - M) M).withDensity
        (fun A => ENNReal.ofReal (((1 + Aᴴ * A).det.re) ^ (-(T : ℝ))))).map (mobius hMT U) =
      (matrixLebesgueMeasure (T - M) M).withDensity
        (fun A => ENNReal.ofReal (((1 + Aᴴ * A).det.re) ^ (-(T : ℝ)))) := by
  let q := T - M
  let μA := matrixLebesgueMeasure q M
  have : μA.IsAddHaarMeasure := isAddHaarMeasure_matrixLebesgueMeasure q M
  let w : Matrix (Fin q) (Fin M) ℂ → ℝ := fun A => ((1 + Aᴴ * A).det.re) ^ (-(T : ℝ))
  let ρA := μA.withDensity (fun A => ENNReal.ofReal (w A))
  let ΩU : Set (Matrix (Fin q) (Fin M) ℂ) := {A | (mobiusDenom hMT U A).det ≠ 0}
  have hΩU_open : IsOpen ΩU := isOpen_mobiusDomain hMT U
  have hΩU_null : μA ΩUᶜ = 0 := measure_compl_mobiusDomain_eq_zero hMT U
  have hΩUinv_null : μA {B : Matrix (Fin q) (Fin M) ℂ | (mobiusDenom hMT U⁻¹ B).det ≠ 0}ᶜ = 0 :=
    measure_compl_mobiusDomain_eq_zero hMT U⁻¹
  have hmeas_tot : Measurable (mobiusTotal hMT U) := measurable_mobiusTotal hMT U
  have hae_ρ : mobius hMT U =ᵐ[ρA] mobiusTotal hMT U :=
    withDensity_absolutelyContinuous _ _ (mobius_ae_eq_mobiusTotal hMT U)
  rw [Measure.map_congr hae_ρ]
  ext E hE
  rw [Measure.map_apply hmeas_tot hE, withDensity_apply _ (hmeas_tot hE), withDensity_apply _ hE]
  have h1 :
      (∫⁻ A in mobiusTotal hMT U ⁻¹' E, ENNReal.ofReal (w A) ∂μA) =
        ∫⁻ A in ΩU, ENNReal.ofReal (w A) *
          (E.indicator (fun _ => (1 : ℝ≥0∞)) (mobius hMT U A)) ∂μA := by
    have hae_set : (mobiusTotal hMT U ⁻¹' E : Set (Matrix (Fin q) (Fin M) ℂ)) =ᵐ[μA]
        (mobiusTotal hMT U ⁻¹' E) ∩ ΩU := by
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · have : (mobiusTotal hMT U ⁻¹' E) \ ((mobiusTotal hMT U ⁻¹' E) ∩ ΩU) ⊆ ΩUᶜ := by
          rintro A ⟨_, hA⟩; exact fun h => hA ⟨‹_›, h⟩
        exact measure_mono_null this hΩU_null
      · have : ((mobiusTotal hMT U ⁻¹' E) ∩ ΩU) \ (mobiusTotal hMT U ⁻¹' E) = ∅ := by
          ext A
          exact ⟨fun h => h.2 h.1.1, False.elim⟩
        rw [this, measure_empty]
    rw [setLIntegral_congr hae_set,
      ← lintegral_indicator ((hmeas_tot hE).inter hΩU_open.measurableSet)]
    have hsplit_ind :
        (∫⁻ A, ((mobiusTotal hMT U ⁻¹' E) ∩ ΩU).indicator
            (fun A => ENNReal.ofReal (w A)) A ∂μA) =
          ∫⁻ A in ΩU, (mobiusTotal hMT U ⁻¹' E).indicator
            (fun A => ENNReal.ofReal (w A)) A ∂μA := by
      rw [← lintegral_indicator hΩU_open.measurableSet]
      refine lintegral_congr fun A => ?_
      by_cases hA : A ∈ ΩU <;> by_cases hEA : mobiusTotal hMT U A ∈ E <;> simp [hA, hEA]
    rw [hsplit_ind]
    refine setLIntegral_congr_fun hΩU_open.measurableSet fun A hA => ?_
    have hA' : (mobiusDenom hMT U A).det ≠ 0 := hA
    have htot : mobiusTotal hMT U A = mobius hMT U A := by simp [mobiusTotal, hA']
    by_cases hB : mobius hMT U A ∈ E <;> simp [htot, hB]
  let f' : Matrix (Fin q) (Fin M) ℂ →
      Matrix (Fin q) (Fin M) ℂ →L[ℝ] Matrix (Fin q) (Fin M) ℂ :=
    fun A => (mulLeftRightCLM (blk22 hMT U.1 - mobius hMT U A * blk12 hMT U.1)
      (mobiusDenom hMT U A)⁻¹).restrictScalars ℝ
  have h2 :
      (∫⁻ A in ΩU, ENNReal.ofReal (w A) *
          (E.indicator (fun _ => (1 : ℝ≥0∞)) (mobius hMT U A)) ∂μA) =
        ∫⁻ A in ΩU,
          ENNReal.ofReal |(f' A).det| *
            (E.indicator (fun B => ENNReal.ofReal (w B)) (mobius hMT U A)) ∂μA := by
    refine setLIntegral_congr_fun hΩU_open.measurableSet fun A hA => ?_
    have hcancel := jacobian_cancellation_mobius hMT U hA
    by_cases hB : mobius hMT U A ∈ E
    · simp only [Set.indicator_of_mem hB, mul_one]
      rw [← ENNReal.ofReal_mul (abs_nonneg _), hcancel]
    · simp [hB]
  have h3 :
      (∫⁻ A in ΩU,
          ENNReal.ofReal |(f' A).det| *
            (E.indicator (fun B => ENNReal.ofReal (w B)) (mobius hMT U A)) ∂μA) =
        ∫⁻ B in mobius hMT U '' ΩU, E.indicator (fun B => ENNReal.ofReal (w B)) B ∂μA :=
    (lintegral_image_eq_lintegral_abs_det_fderiv_mul μA hΩU_open.measurableSet
      (fun A hA => (hasFDerivAt_mobius hMT U hA).hasFDerivWithinAt)
      (injOn_mobius_domain hMT U) _).symm
  have h4 :
      (∫⁻ B in mobius hMT U '' ΩU, E.indicator (fun B => ENNReal.ofReal (w B)) B ∂μA) =
        ∫⁻ B in E, ENNReal.ofReal (w B) ∂μA := by
    have hae_inv :
        ∀ᵐ B ∂μA, B ∈ {B : Matrix (Fin q) (Fin M) ℂ | (mobiusDenom hMT U⁻¹ B).det ≠ 0} :=
      ae_iff.2 hΩUinv_null
    rw [image_mobius_domain hMT U, Measure.restrict_eq_self_of_ae_mem hae_inv,
      lintegral_indicator hE]
  exact h1.trans (h2.trans (h3.trans h4))

private lemma eq_of_subsingleton_univ_eq {α : Type*} [MeasurableSpace α] [Subsingleton α]
    {μ ν : Measure α} (h : μ Set.univ = ν Set.univ) : μ = ν := by
  ext s _
  rcases eq_empty_or_nonempty s with rfl | ⟨x₀, hx₀⟩
  · simp
  · have hs : s = Set.univ := Set.eq_univ_iff_forall.2 fun y => Subsingleton.elim y x₀ ▸ hx₀
    rw [hs, h]

/-- Pushing forward the restricted Lebesgue measure on `opUnitBall (T - M) M` along
`ballToGrassmannian M T hMT` yields `grassmannianVolumeMeasure M T hMT` (**Corollary 1**,
`cor:integrales2`). -/
theorem map_ballToGrassmannian_matrixLebesgueMeasure (M T : ℕ) (hMT : M ≤ T) :
    ((matrixLebesgueMeasure (T - M) M).restrict (opUnitBall (T - M) M)).map
        (ballToGrassmannian M T hMT) =
      grassmannianVolumeMeasure M T hMT := by
  have hmeas_ball := measurable_ballToGrassmannian M T hMT
  have hsub_case : (M = 0 ∨ M = T) →
      ((matrixLebesgueMeasure (T - M) M).restrict (opUnitBall (T - M) M)).map
          (ballToGrassmannian M T hMT) =
        grassmannianVolumeMeasure M T hMT := fun hsub => by
    have : Subsingleton (TauCeti.finiteGrassmannian ℂ M T) := by
      rcases hsub with rfl | rfl <;> infer_instance
    have hdim : T - M = 0 ∨ M = 0 := by omega
    have : Subsingleton (Matrix (Fin (T - M)) (Fin M) ℂ) := ⟨fun A B => by
      ext i j; rcases hdim with hq | hm
      · exact Fin.elim0 (hq ▸ i)
      · exact Fin.elim0 (hm ▸ j)⟩
    have hball : opUnitBall (T - M) M = Set.univ := Set.eq_univ_iff_forall.2 fun A => by
      simp [Subsingleton.elim A 0, mem_opUnitBall_iff, matOpNorm_eq_norm]
    have hdens : (fun A : Matrix (Fin (T - M)) (Fin M) ℂ =>
        ENNReal.ofReal (((1 + Aᴴ * A).det.re) ^ (-(T : ℝ)))) =
        (1 : Matrix (Fin (T - M)) (Fin M) ℂ → ℝ≥0∞) :=
      funext fun A => by simp [Subsingleton.elim A 0]
    apply eq_of_subsingleton_univ_eq
    rw [Measure.map_apply hmeas_ball MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball,
      grassmannianVolumeMeasure_def, hdens, withDensity_one,
      Measure.map_apply (show Measurable (fun A => ballToGrassmannian M T hMT (thetaMatrix A))
        from hmeas_ball.comp contDiff_thetaMatrix.continuous.measurable)
        MeasurableSet.univ, Set.preimage_univ]
  rcases eq_or_lt_of_le (Nat.zero_le M) with rfl | _
  · exact hsub_case (Or.inl rfl)
  rcases eq_or_lt_of_le hMT with rfl | _
  · exact hsub_case (Or.inr rfl)
  let q := T - M
  let μA := matrixLebesgueMeasure q M
  let w : Matrix (Fin q) (Fin M) ℂ → ℝ := fun A => ((1 + Aᴴ * A).det.re) ^ (-(T : ℝ))
  let ρA : Measure (Matrix (Fin q) (Fin M) ℂ) := μA.withDensity (fun A => ENNReal.ofReal (w A))
  have hθ_cont : Continuous (thetaMatrix : Matrix (Fin q) (Fin M) ℂ → _) :=
    contDiff_thetaMatrix.continuous
  have hmap_θ : ρA.map thetaMatrix = μA.restrict (opUnitBall q M) := by
    ext E hE
    rw [Measure.map_apply hθ_cont.measurable hE, Measure.restrict_apply hE]
    conv_lhs => rw [withDensity_apply _ (hθ_cont.measurable hE)]
    have hind : (fun A => ENNReal.ofReal (w A) *
        E.indicator (fun _ => (1 : ℝ≥0∞)) (thetaMatrix A)) =
        (thetaMatrix ⁻¹' E).indicator (fun A => ENNReal.ofReal (w A)) := by
      ext A; by_cases hA : thetaMatrix A ∈ E <;> simp [hA]
    rw [← lintegral_indicator (hθ_cont.measurable hE), ← hind, lintegral_thetaMatrix_eq hMT]
    have hcongr : (∫⁻ W in opUnitBall q M,
        E.indicator (fun _ => (1 : ℝ≥0∞)) (thetaMatrix (thetaMatrixInv W)) ∂μA) =
        ∫⁻ W in opUnitBall q M, E.indicator (fun _ => (1 : ℝ≥0∞)) W ∂μA :=
      setLIntegral_congr_fun (isOpen_opUnitBall q M).measurableSet fun W hW => by
        rw [thetaMatrix_thetaMatrixInv hW]
    rw [hcongr, lintegral_indicator hE, setLIntegral_one, Measure.restrict_apply hE]
  rw [← hmap_θ, Measure.map_map hmeas_ball hθ_cont.measurable, grassmannianVolumeMeasure_def]
  rfl

/-- Left $U(T)$-invariance of `grassmannianVolumeMeasure M T hMT`. -/
theorem map_smul_grassmannianVolumeMeasure (M T : ℕ) (hMT : M ≤ T)
    (U : Matrix.unitaryGroup (Fin T) ℂ) :
    (grassmannianVolumeMeasure M T hMT).map (U • ·) = grassmannianVolumeMeasure M T hMT := by
  have hsub_case : (M = 0 ∨ M = T) →
      (grassmannianVolumeMeasure M T hMT).map (U • ·) =
        grassmannianVolumeMeasure M T hMT := fun hsub => by
    have : Subsingleton (TauCeti.finiteGrassmannian ℂ M T) := by
      rcases hsub with rfl | rfl <;> infer_instance
    apply eq_of_subsingleton_univ_eq
    rw [Measure.map_apply (continuous_const_smul U).measurable MeasurableSet.univ,
      Set.preimage_univ]
  rcases eq_or_lt_of_le (Nat.zero_le M) with rfl | _
  · exact hsub_case (Or.inl rfl)
  rcases eq_or_lt_of_le hMT with rfl | _
  · exact hsub_case (Or.inr rfl)
  let q := T - M
  let μA := matrixLebesgueMeasure q M
  let w : Matrix (Fin q) (Fin M) ℂ → ℝ := fun A => ((1 + Aᴴ * A).det.re) ^ (-(T : ℝ))
  let ρA : Measure (Matrix (Fin q) (Fin M) ℂ) := μA.withDensity (fun A => ENNReal.ofReal (w A))
  let ψ : Matrix (Fin q) (Fin M) ℂ → TauCeti.finiteGrassmannian ℂ M T :=
    fun A => ballToGrassmannian M T hMT (thetaMatrix A)
  have hψ_meas : Measurable ψ :=
    (measurable_ballToGrassmannian M T hMT).comp contDiff_thetaMatrix.continuous.measurable
  rw [grassmannianVolumeMeasure_def, Measure.map_map (continuous_const_smul U).measurable hψ_meas]
  have hae : (fun A => U • ψ A) =ᵐ[ρA] (ψ ∘ mobiusTotal hMT U) := by
    filter_upwards [compl_mem_ae_iff.2 (withDensity_absolutelyContinuous _ _
      (measure_compl_mobiusDomain_eq_zero hMT U))] with A hA
    have hA' : (mobiusDenom hMT U A).det ≠ 0 := not_not.1 hA
    simp only [ψ, Function.comp_apply, show mobiusTotal hMT U A = mobius hMT U A by
      simp [mobiusTotal, hA'], ballToGrassmannian_thetaMatrix_eq]
    exact unitaryGroup_smul_graphMatrix hMT U A hA'
  change Measure.map (fun A => U • ψ A) ρA = Measure.map ψ ρA
  rw [Measure.map_congr hae, ← Measure.map_map hψ_meas (measurable_mobiusTotal hMT U),
    ← Measure.map_congr (withDensity_absolutelyContinuous _ _ (mobius_ae_eq_mobiusTotal hMT U)),
    map_mobius_weighted hMT U]

end Papers.arxiv_2209_04172
