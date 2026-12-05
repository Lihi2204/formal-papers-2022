module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v1),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_03810.Consensus
public import Papers.arxiv_2210_03810.Defs
public import Papers.arxiv_2210_03810.MinimizationDet
public import Papers.arxiv_2210_03810.MinimizationStoch
public import Papers.arxiv_2210_03810.Oracles
public import Papers.arxiv_2210_03810.RobustLeastSquares
public import Papers.arxiv_2210_03810.SaddleEnvelope
public import Papers.arxiv_2210_03810.SaddlePointDet

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Probability.Independence.InfinitePi

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

Verifies simultaneously across all hypotheses of the deterministic and stochastic decentralized
minimization and saddle-point theorems on a genuine, non-degenerate intended-domain instance
under standard Lean axioms.

## Main declarations

* **Network**: `not_connected_lazyPeriodicGraphFinThree`,
  `metropolis_lazyPeriodicGraphFinThree_properties`.
* **3-node rank-deficient RLS**: `rlsThreeA`, `rlsThreeA_def`, `rlsThreeB`, `rlsThreeB_def`,
  `rlsThreeY₀`, `rlsThreeY₀_def`, `sumSaddle_rlsThree_eq`, `sumGradX_rlsThree_apply`,
  `sumGradY_rlsThree_apply`, `det_rlsHessX_rlsThree`, `det_rlsHessY_rlsThree`,
  `not_strongConvexOn_rlsThree_fst`, `not_strongConcaveOn_rlsThree_snd`,
  `smallestPosEigenvalue_rlsThree`, `isLocalBlockSmoothFamily_rlsThree`, `isTwoSidedPL_rlsThree`,
  `primalEnvelope_rlsThree_eq`, `sInf_range_primalEnvelope_rlsThree`,
  `optSet_primalEnvelope_rlsThree`, `optSet_primalEnvelope_rlsThree_nontrivial`,
  `norm_stackedGradX_rlsThree_eq`, `norm_stackedGradY_rlsThree_eq`.
* **Minimization slice**: `rlsThreeMinObj`, `rlsThreeMinGrad`, `sumObj_rlsThreeMinObj_eq`,
  `sumGrad_rlsThreeMinGrad_apply`, `isLocalSmoothFamily_rlsThreeMin`,
  `isPolyakLojasiewicz_rlsThreeMin`, `not_strongConvexOn_rlsThreeMin`, `optSet_rlsThreeMin`,
  `optSet_rlsThreeMin_nontrivial`, `norm_stackedGrad_rlsThreeMin_eq`.
* **Fair-coin product & oracles**: `fairCoinMeasure`, `coinSpace`, `coinMeasure`, `coinDraw`,
  `iIndepFun_coinDraw`, `map_coinDraw_coinMeasure`, `detPertOracle`,
  `isDetBiasedOracle_detPertOracle`, `pertOracle`, `isBiasedGradOracle_pertOracle`,
  `isBiasedGradOracle_pertOracle_pos`, `stronglyMeasurable_pertOracle`.
* **End-to-end witnesses**: `rlsThreeBiasVec`, `rlsThreeNoiseVec`, `witness_main_theorem_det`,
  `witness_main_theorem_stoch`, `witness_main_theorem_sp_det`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Time-Varying Disconnected Three-Node Network with Metropolis Weights -/

section DisconnectedNetwork

private lemma lazyPeriodicGraphFinThree_congr {a b : ℕ} (h : Even a ↔ Even b) :
    lazyPeriodicGraphFinThree a = lazyPeriodicGraphFinThree b := by
  ext i j
  let P := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  let Q := (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  change (if Even a then P else Q) ↔ (if Even b then P else Q); simp [h]

/-- Every individual time snapshot of `lazyPeriodicGraphFinThree` is disconnected. -/
theorem not_connected_lazyPeriodicGraphFinThree (k : ℕ) :
    ¬ (lazyPeriodicGraphFinThree k).Connected := by
  by_cases hk : Even k
  · rw [lazyPeriodicGraphFinThree_congr (by simp [hk] : Even k ↔ Even 0)]
    exact not_connected_lazyPeriodicGraphFinThree_zero
  · rw [lazyPeriodicGraphFinThree_congr (by simp [hk, Nat.not_even_one] : Even k ↔ Even 1)]
    exact not_connected_lazyPeriodicGraphFinThree_one

/-- Joint network properties for Metropolis weights over `lazyPeriodicGraphFinThree`. -/
theorem metropolis_lazyPeriodicGraphFinThree_properties :
    (∀ k : ℕ, ¬ (lazyPeriodicGraphFinThree k).Connected) ∧
      IsTauConnectedGraphSeq lazyPeriodicGraphFinThree 2 ∧
      IsMixingMatrixSeq lazyPeriodicGraphFinThree
        (fun k ↦ metropolisMatrix (lazyPeriodicGraphFinThree k)) 2 (1 / 144) :=
  ⟨not_connected_lazyPeriodicGraphFinThree, isTauConnectedGraphSeq_lazyPeriodicGraphFinThree,
    isMixingMatrixSeq_metropolis_lazyPeriodicGraphFinThree⟩

end DisconnectedNetwork

/-! ### 2. Three-Node Rank-Deficient RLS (`dx = 2, dy = 2, α = 2`) -/

section ThreeNodeRLS

/-- Primal design matrices `A_i = [[1, 1], [0, 0]]` for the 3-node rank-deficient RLS witness. -/
def rlsThreeA (_ : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r _ ↦ if r = 0 then 1 else 0
/-- Defining formula for `rlsThreeA`. -/
theorem rlsThreeA_def (i : Fin 3) :
    rlsThreeA i = Matrix.of fun r _ : Fin 2 ↦ if r = 0 then (1 : ℝ) else 0 := by rfl
/-- Entrywise evaluation of `rlsThreeA`. -/
@[simp, grind =] theorem rlsThreeA_apply (i : Fin 3) (r c : Fin 2) :
    rlsThreeA i r c = if r = 0 then 1 else 0 := by rfl

/-- Dual perturbation matrices `B_i = [[1, -1], [0, 0]]` for the 3-node rank-deficient witness. -/
def rlsThreeB (_ : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if r = 0 then (if c = 0 then 1 else -1) else 0
/-- Defining formula for `rlsThreeB`. -/
theorem rlsThreeB_def (i : Fin 3) :
    rlsThreeB i =
      Matrix.of fun r c : Fin 2 ↦ if r = 0 then (if c = 0 then (1 : ℝ) else -1) else 0 := by
  rfl
/-- Entrywise evaluation of `rlsThreeB`. -/
@[simp, grind =] theorem rlsThreeB_apply (i : Fin 3) (r c : Fin 2) :
    rlsThreeB i r c = if r = 0 then (if c = 0 then 1 else -1) else 0 := by rfl

/-- Heterogeneous node observations `y_{0,0} = (3, 0)` and `y_{1,0} = y_{2,0} = (0, 0)`. -/
def rlsThreeY₀ (i : Fin 3) : NodeVec 2 :=
  WithLp.toLp 2 fun r : Fin 2 ↦ if r = 0 then (if i = 0 then (3 : ℝ) else 0) else 0
/-- Defining formula for `rlsThreeY₀`. -/
theorem rlsThreeY₀_def (i : Fin 3) :
    rlsThreeY₀ i =
      WithLp.toLp 2 fun r : Fin 2 ↦ if r = 0 then (if i = 0 then (3 : ℝ) else 0) else 0 := by
  rfl
/-- Coordinate evaluation of `rlsThreeY₀`. -/
@[simp, grind =] theorem rlsThreeY₀_apply (i : Fin 3) (r : Fin 2) :
    rlsThreeY₀ i r = if r = 0 then (if i = 0 then 3 else 0) else 0 := by rfl

private lemma fin3_one_ne_zero : (1 : Fin 3) ≠ 0 := by decide
private lemma fin3_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma rlsThreeA_toEuclideanLin_apply (i : Fin 3) (x : NodeVec 2) (r : Fin 2) :
    (rlsThreeA i).toEuclideanLin x r = if r = 0 then x 0 + x 1 else 0 := by
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma rlsThreeB_toEuclideanLin_apply (i : Fin 3) (y : NodeVec 2) (r : Fin 2) :
    (rlsThreeB i).toEuclideanLin y r = if r = 0 then y 0 - y 1 else 0 := by
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private lemma nodeVec2_norm_sq_three (v : NodeVec 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma rlsThree_gradX_coord (i : Fin 3) (x y : NodeVec 2) (c : Fin 2) :
    rlsLocalGradX rlsThreeA rlsThreeB rlsThreeY₀ i x y c =
      (x 0 + x 1) - (if i = 0 then (3 : ℝ) else 0) - (y 0 - y 1) := by
  fin_cases i <;> fin_cases c <;>
    simp [rlsLocalGradX_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma rlsThree_gradY_coord (i : Fin 3) (x y : NodeVec 2) (c : Fin 2) :
    rlsLocalGradY rlsThreeA rlsThreeB rlsThreeY₀ 2 i x y c =
      (if c = 0 then (1 : ℝ) else -1) *
        (-((x 0 + x 1) - (if i = 0 then (3 : ℝ) else 0) + (y 0 - y 1))) := by
  fin_cases i <;> fin_cases c <;>
    simp [rlsLocalGradY_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma rlsHessX_rlsThree_eq :
    rlsHessX rlsThreeA = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply]

private lemma rlsHessY_rlsThree_eq :
    rlsHessY rlsThreeB 2 = Matrix.of fun r c : Fin 2 ↦ if r = c then (1 : ℝ) else -1 := by
  ext r c; fin_cases r <;> fin_cases c <;> (simp [Matrix.mul_apply]; norm_num)

private lemma not_posDef_of_mulVec_zero {M : Matrix (Fin 2) (Fin 2) ℝ} {v : Fin 2 → ℝ}
    (hv : v ≠ 0) (hmul : M *ᵥ v = 0) : ¬ M.PosDef := fun hpd ↦ by
  have hpos := hpd.dotProduct_mulVec_pos hv; rw [hmul, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Closed-form expression for the average saddle payoff of the 3-node RLS instance (`α = 2`). -/
theorem sumSaddle_rlsThree_eq (x y : NodeVec 2) :
    sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x y =
      (1 / 2 : ℝ) * (x 0 + x 1 - (y 0 - y 1) - 1) ^ 2 - (y 0 - y 1) ^ 2 + 1 := by
  rw [sumSaddle_apply, Fin.sum_univ_three]
  simp_rw [rlsLocalObj_apply, nodeVec2_norm_sq_three]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, rlsThreeA_toEuclideanLin_apply,
    rlsThreeB_toEuclideanLin_apply, rlsThreeY₀_apply, fin3_one_ne_zero, fin3_two_ne_zero,
    fin2_one_ne_zero, ↓reduceIte]; ring

/-- Coordinate formula for `sumGradX` on the 3-node rank-deficient RLS instance. -/
theorem sumGradX_rlsThree_apply (x y : NodeVec 2) (c : Fin 2) :
    sumGradX (rlsLocalGradX rlsThreeA rlsThreeB rlsThreeY₀) x y c =
      x 0 + x 1 - (y 0 - y 1) - 1 := by
  rw [sumGradX_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Fin.sum_univ_three]
  simp_rw [rlsThree_gradX_coord]
  simp only [fin3_one_ne_zero, fin3_two_ne_zero, ↓reduceIte, smul_eq_mul]; ring

/-- Coordinate formula for `sumGradY` on the 3-node rank-deficient RLS instance. -/
theorem sumGradY_rlsThree_apply (x y : NodeVec 2) (c : Fin 2) :
    sumGradY (rlsLocalGradY rlsThreeA rlsThreeB rlsThreeY₀ 2) x y c =
      (if c = 0 then (1 : ℝ) else -1) * (-(x 0 + x 1 + (y 0 - y 1) - 1)) := by
  rw [sumGradY_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Fin.sum_univ_three]
  simp_rw [rlsThree_gradY_coord]
  simp only [fin3_one_ne_zero, fin3_two_ne_zero, ↓reduceIte, smul_eq_mul]; ring

/-- `rlsHessX rlsThreeA` is singular (`det = 0`), has nontrivial kernel, and is not `PosDef`. -/
theorem det_rlsHessX_rlsThree :
    (rlsHessX rlsThreeA).det = 0 ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ rlsHessX rlsThreeA *ᵥ v = 0) ∧
      ¬ (rlsHessX rlsThreeA).PosDef := by
  let v : Fin 2 → ℝ := fun c ↦ if c = 0 then 1 else -1
  have hv : v ≠ 0 := fun h0 ↦ by simpa [v] using congr_fun h0 0
  have hmul : rlsHessX rlsThreeA *ᵥ v = 0 := by
    rw [rlsHessX_rlsThree_eq]; ext r; fin_cases r <;> simp [v, Matrix.mulVec, dotProduct]
  exact ⟨by rw [rlsHessX_rlsThree_eq, Matrix.det_fin_two]; simp, ⟨v, hv, hmul⟩,
    not_posDef_of_mulVec_zero hv hmul⟩

/-- `rlsHessY rlsThreeB 2` is singular (`det = 0`), has nontrivial kernel, and is not `PosDef`. -/
theorem det_rlsHessY_rlsThree :
    (rlsHessY rlsThreeB 2).det = 0 ∧
      (∃ w : Fin 2 → ℝ, w ≠ 0 ∧ rlsHessY rlsThreeB 2 *ᵥ w = 0) ∧
      ¬ (rlsHessY rlsThreeB 2).PosDef := by
  let w : Fin 2 → ℝ := fun _ ↦ 1
  have hw : w ≠ 0 := fun h0 ↦ by simpa [w] using congr_fun h0 0
  have hmul : rlsHessY rlsThreeB 2 *ᵥ w = 0 := by
    rw [rlsHessY_rlsThree_eq]; ext r; fin_cases r <;> simp [w, Matrix.mulVec, dotProduct]
  exact ⟨by rw [rlsHessY_rlsThree_eq, Matrix.det_fin_two]; norm_num, ⟨w, hw, hmul⟩,
    not_posDef_of_mulVec_zero hw hmul⟩

/-- For every `y` and `0 < m`, the primal slice of the 3-node RLS instance is not `m`-strongly
convex on `univ`. -/
theorem not_strongConvexOn_rlsThree_fst (y : NodeVec 2) {m : ℝ} (hm : 0 < m) :
    ¬ StrongConvexOn univ m
      (fun x ↦ sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x y) := by
  intro hsc; let s : ℝ := y 0 - y 1 + 1
  let xStar : NodeVec 2 := WithLp.toLp 2 ![s, 0]; let x₁ : NodeVec 2 := WithLp.toLp 2 ![s + 1, -1]
  have hmin : IsMinOn
      (fun x ↦ sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x y) univ xStar := by
    intro x _; change sumSaddle _ xStar y ≤ sumSaddle _ x y
    rw [sumSaddle_rlsThree_eq, sumSaddle_rlsThree_eq]
    have h0 : xStar 0 + xStar 1 - (y 0 - y 1) - 1 = 0 := by simp [xStar, s]
    rw [h0]; nlinarith [sq_nonneg (x 0 + x 1 - (y 0 - y 1) - 1)]
  have hle := hsc.half_mul_norm_sub_sq_le_of_isMin hmin x₁
  have heq : sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x₁ y -
      sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) xStar y = 0 := by
    rw [sumSaddle_rlsThree_eq, sumSaddle_rlsThree_eq]; simp [x₁, xStar, s]
  have hnorm : ‖x₁ - xStar‖ ^ 2 = 2 := by
    rw [nodeVec2_norm_sq_three]; simp [x₁, xStar]; norm_num
  change m / 2 * ‖x₁ - xStar‖ ^ 2 ≤ _ at hle; rw [heq, hnorm] at hle; linarith

/-- For every `x` and `0 < m`, the dual slice of the 3-node RLS instance is not `m`-strongly
concave on `univ`. -/
theorem not_strongConcaveOn_rlsThree_snd (x : NodeVec 2) {m : ℝ} (hm : 0 < m) :
    ¬ StrongConcaveOn univ m
      (fun y ↦ sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x y) := by
  rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg]; intro hsc
  let u : ℝ := 1 - (x 0 + x 1)
  let yStar : NodeVec 2 := WithLp.toLp 2 ![u, 0]; let y₁ : NodeVec 2 := WithLp.toLp 2 ![u + 1, 1]
  have hcompl : ∀ y : NodeVec 2,
      -sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x y =
        (1 / 2 : ℝ) * (x 0 + x 1 + (y 0 - y 1) - 1) ^ 2 - (x 0 + x 1 - 1) ^ 2 - 1 := fun y ↦ by
    rw [sumSaddle_rlsThree_eq]; ring
  have hmin : IsMinOn
      (fun y ↦ -sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x y) univ yStar := by
    intro y _; change -sumSaddle _ x yStar ≤ -sumSaddle _ x y
    rw [hcompl yStar, hcompl y]
    have h0 : x 0 + x 1 + (yStar 0 - yStar 1) - 1 = 0 := by simp [yStar, u]
    rw [h0]; nlinarith [sq_nonneg (x 0 + x 1 + (y 0 - y 1) - 1)]
  have hle := hsc.half_mul_norm_sub_sq_le_of_isMin hmin y₁
  have heq : (-sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x y₁) -
      (-sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x yStar) = 0 := by
    rw [hcompl y₁, hcompl yStar]; simp [y₁, yStar, u]
  have hnorm : ‖y₁ - yStar‖ ^ 2 = 2 := by
    rw [nodeVec2_norm_sq_three]; simp [y₁, yStar]; norm_num
  change m / 2 * ‖y₁ - yStar‖ ^ 2 ≤
    (-sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x y₁) -
      (-sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x yStar) at hle
  rw [heq, hnorm] at hle; linarith

/-- Both singular Hessians `rlsHessX rlsThreeA` and `rlsHessY rlsThreeB 2` have smallest strictly
positive eigenvalue equal to `2`. -/
theorem smallestPosEigenvalue_rlsThree :
    smallestPosEigenvalue (posSemidef_rlsHessX rlsThreeA).isHermitian = 2 ∧
      smallestPosEigenvalue
        (posSemidef_rlsHessY rlsThreeB (by norm_num : (1 : ℝ) < 2)).isHermitian = 2 := by
  refine ⟨smallestPosEigenvalue_eq_of_mul_self_eq_smul _ zero_lt_two ?_ ?_,
    smallestPosEigenvalue_eq_of_mul_self_eq_smul _ zero_lt_two ?_ ?_⟩
  · rw [rlsHessX_rlsThree_eq]; ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply]
  · intro h0; have h00 := congr_fun (congr_fun h0 0) 0
    rw [rlsHessX_rlsThree_eq] at h00; simp at h00
  · rw [rlsHessY_rlsThree_eq]; ext r c; fin_cases r <;> fin_cases c <;>
      (simp [Matrix.mul_apply]; norm_num)
  · intro h0; have h00 := congr_fun (congr_fun h0 0) 0
    rw [rlsHessY_rlsThree_eq] at h00; simp at h00

/-- Local block smoothness of the 3-node rank-deficient RLS instance (`α = 2 > 1`). -/
theorem isLocalBlockSmoothFamily_rlsThree :
    IsLocalBlockSmoothFamily (rlsLipXX rlsThreeA) (rlsLipXY rlsThreeA rlsThreeB)
      (rlsLipYX rlsThreeA rlsThreeB) (rlsLipYY rlsThreeB 2)
      (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2)
      (rlsLocalGradX rlsThreeA rlsThreeB rlsThreeY₀)
      (rlsLocalGradY rlsThreeA rlsThreeB rlsThreeY₀ 2) :=
  isLocalBlockSmoothFamily_rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ one_lt_two

/-- The 3-node rank-deficient RLS instance satisfies `IsTwoSidedPL 2 2`. -/
theorem isTwoSidedPL_rlsThree :
    IsTwoSidedPL 2 2 (sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2))
      (sumGradX (rlsLocalGradX rlsThreeA rlsThreeB rlsThreeY₀))
      (sumGradY (rlsLocalGradY rlsThreeA rlsThreeB rlsThreeY₀ 2)) := by
  rw [isTwoSidedPL_iff]; obtain ⟨hX, hY⟩ := smallestPosEigenvalue_rlsThree
  exact ⟨fun y ↦ by
    simpa only [hX] using isPolyakLojasiewicz_rlsObj_fst rlsThreeA rlsThreeB rlsThreeY₀ 2 y,
    fun x ↦ by
    simpa only [hY] using
      isPolyakLojasiewicz_neg_rlsObj_snd rlsThreeA rlsThreeB rlsThreeY₀ one_lt_two x⟩

/-- Closed-form primal envelope `(x 0 + x 1 - 1) ^ 2 + 1` for the 3-node RLS instance. -/
theorem primalEnvelope_rlsThree_eq (x : NodeVec 2) :
    primalEnvelope (sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2)) x =
      (x 0 + x 1 - 1) ^ 2 + 1 := by
  let yStar : NodeVec 2 := WithLp.toLp 2 ![1 - (x 0 + x 1), 0]
  have hy : sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x yStar =
      primalEnvelope (sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2)) x := by
    rw [apply_eq_primalEnvelope_iff_gradY_eq_zero
      isLocalBlockSmoothFamily_rlsThree.isBlockSmooth_sumSaddle isTwoSidedPL_rlsThree]
    ext c; rw [sumGradY_rlsThree_apply]; fin_cases c <;> simp [yStar]
  rw [← hy, sumSaddle_rlsThree_eq]; simp [yStar]; ring

/-- Minimum value of the primal envelope for the 3-node RLS instance equals `1`. -/
theorem sInf_range_primalEnvelope_rlsThree :
    sInf (Set.range (primalEnvelope (sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2)))) =
      1 := by
  refine le_antisymm (csInf_le (bddBelow_range_primalEnvelope isTwoSidedPL_rlsThree)
    ⟨WithLp.toLp 2 ![1, 0], by rw [primalEnvelope_rlsThree_eq]; simp⟩)
    (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨x, rfl⟩; rw [primalEnvelope_rlsThree_eq]; linarith [sq_nonneg (x 0 + x 1 - 1)]

/-- Optimal solution set of the primal envelope for the 3-node RLS instance is
`{x | x 0 + x 1 = 1}`. -/
theorem optSet_primalEnvelope_rlsThree :
    optSet (primalEnvelope (sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2))) 1 =
      {x : NodeVec 2 | x 0 + x 1 = 1} := by
  ext x; rw [mem_optSet_iff, primalEnvelope_rlsThree_eq, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by linarith [sq_eq_zero_iff.1 (by linarith : (x 0 + x 1 - 1) ^ 2 = 0)],
    fun h ↦ by rw [h]; norm_num⟩

/-- The optimal solution set of the 3-node RLS primal envelope is non-singleton. -/
theorem optSet_primalEnvelope_rlsThree_nontrivial :
    let opt := optSet
      (primalEnvelope (sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2))) 1
    ∃ x₁ x₂ : NodeVec 2, x₁ ≠ x₂ ∧ x₁ ∈ opt ∧ x₂ ∈ opt := by
  refine ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], fun h ↦ ?_, ?_, ?_⟩
  · have h0 := congrArg (fun v : NodeVec 2 ↦ v 0) h; simp at h0
  · rw [optSet_primalEnvelope_rlsThree, Set.mem_ofPred_eq]; simp
  · rw [optSet_primalEnvelope_rlsThree, Set.mem_ofPred_eq]; simp

private lemma rlsThree_opt_coords {xStar yStar : NodeVec 2}
    (hx : primalEnvelope (sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2)) xStar = 1)
    (hy : sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) xStar yStar = 1) :
    xStar 0 + xStar 1 = 1 ∧ yStar 0 - yStar 1 = 0 := by
  have hx1 : xStar 0 + xStar 1 = 1 := by
    rw [primalEnvelope_rlsThree_eq] at hx
    linarith [sq_eq_zero_iff.1 (by linarith : (xStar 0 + xStar 1 - 1) ^ 2 = 0)]
  rw [sumSaddle_rlsThree_eq, hx1] at hy
  exact ⟨hx1, sq_eq_zero_iff.1 (by nlinarith : (yStar 0 - yStar 1) ^ 2 = 0)⟩

/-- At every primal optimum `xStar` (`xStar 0 + xStar 1 = 1`) and dual maximizer `yStar`, the
stacked local `x`-gradient has heterogeneous non-zero norm `2 * √3`. -/
theorem norm_stackedGradX_rlsThree_eq {xStar yStar : NodeVec 2}
    (hx : primalEnvelope (sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2)) xStar = 1)
    (hy : sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) xStar yStar = 1) :
    ‖stackedGradX (rlsLocalGradX rlsThreeA rlsThreeB rlsThreeY₀)
      (consensusLift 3 xStar) (consensusLift 3 yStar)‖ = 2 * Real.sqrt 3 := by
  obtain ⟨hx1, hy0⟩ := rlsThree_opt_coords hx hy
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp_rw [nodeVec2_norm_sq_three, stackedGradX_apply, consensusLift_apply, rlsThree_gradX_coord]
  simp only [hx1, hy0, ↓reduceIte, fin3_one_ne_zero, fin3_two_ne_zero]
  conv_rhs => rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- At every primal optimum `xStar` (`xStar 0 + xStar 1 = 1`) and dual maximizer `yStar`, the
stacked local `y`-gradient has heterogeneous non-zero norm `2 * √3`. -/
theorem norm_stackedGradY_rlsThree_eq {xStar yStar : NodeVec 2}
    (hx : primalEnvelope (sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2)) xStar = 1)
    (hy : sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) xStar yStar = 1) :
    ‖stackedGradY (rlsLocalGradY rlsThreeA rlsThreeB rlsThreeY₀ 2)
      (consensusLift 3 xStar) (consensusLift 3 yStar)‖ = 2 * Real.sqrt 3 := by
  obtain ⟨hx1, hy0⟩ := rlsThree_opt_coords hx hy
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp_rw [nodeVec2_norm_sq_three, stackedGradY_apply, consensusLift_apply, rlsThree_gradY_coord]
  simp only [hx1, hy0, ↓reduceIte, fin3_one_ne_zero, fin3_two_ne_zero, fin2_one_ne_zero]
  conv_rhs => rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Pure minimization objective obtained from the `y = 0` slice of the 3-node RLS instance. -/
noncomputable def rlsThreeMinObj (i : Fin 3) (x : NodeVec 2) : ℝ :=
  rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2 i x 0
/-- Defining formula for `rlsThreeMinObj`. -/
theorem rlsThreeMinObj_def (i : Fin 3) (x : NodeVec 2) :
    rlsThreeMinObj i x = rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2 i x 0 := by rfl
/-- Evaluation of `rlsThreeMinObj`. -/
@[simp, grind =] theorem rlsThreeMinObj_apply (i : Fin 3) (x : NodeVec 2) :
    rlsThreeMinObj i x = (1 / 2 : ℝ) * ‖(rlsThreeA i).toEuclideanLin x - rlsThreeY₀ i‖ ^ 2 := by
  simp [rlsThreeMinObj_def, rlsLocalObj_apply]

/-- Local gradient of `rlsThreeMinObj`. -/
noncomputable def rlsThreeMinGrad (i : Fin 3) (x : NodeVec 2) : NodeVec 2 :=
  rlsLocalGradX rlsThreeA rlsThreeB rlsThreeY₀ i x 0
/-- Defining formula for `rlsThreeMinGrad`. -/
theorem rlsThreeMinGrad_def (i : Fin 3) (x : NodeVec 2) :
    rlsThreeMinGrad i x = rlsLocalGradX rlsThreeA rlsThreeB rlsThreeY₀ i x 0 := by rfl
/-- Evaluation of `rlsThreeMinGrad`. -/
@[simp, grind =] theorem rlsThreeMinGrad_apply (i : Fin 3) (x : NodeVec 2) :
    rlsThreeMinGrad i x = (rlsThreeA i)ᵀ.toEuclideanLin
      ((rlsThreeA i).toEuclideanLin x - rlsThreeY₀ i) := by
  simp [rlsThreeMinGrad_def, rlsLocalGradX_apply]

/-- Closed-form average objective `sumObj rlsThreeMinObj x = (1/2)*(x 0 + x 1 - 1)^2 + 1`. -/
theorem sumObj_rlsThreeMinObj_eq (x : NodeVec 2) :
    sumObj rlsThreeMinObj x = (1 / 2 : ℝ) * (x 0 + x 1 - 1) ^ 2 + 1 := by
  have hsum : sumObj rlsThreeMinObj x =
      sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x 0 := by
    simp [sumObj_apply, sumSaddle_apply]
  rw [hsum, sumSaddle_rlsThree_eq]; simp

/-- Coordinate formula for `sumGrad rlsThreeMinGrad`. -/
theorem sumGrad_rlsThreeMinGrad_apply (x : NodeVec 2) (c : Fin 2) :
    sumGrad rlsThreeMinGrad x c = x 0 + x 1 - 1 := by
  have hsum : sumGrad rlsThreeMinGrad x =
      sumGradX (rlsLocalGradX rlsThreeA rlsThreeB rlsThreeY₀) x 0 := by
    ext j; simp [sumGrad_apply, sumGradX_apply]
  rw [hsum, sumGradX_rlsThree_apply]; simp

/-- Local smoothness of `rlsThreeMinObj` with gradient `rlsThreeMinGrad`. -/
theorem isLocalSmoothFamily_rlsThreeMin :
    IsLocalSmoothFamily (rlsLipXX rlsThreeA) rlsThreeMinObj rlsThreeMinGrad := fun i ↦
  ⟨(isLocalBlockSmoothFamily_rlsThree i).1,
    (isLocalBlockSmoothFamily_rlsThree i).2.2.2.2.hasLipschitzGrad_fst 0⟩

/-- `sumObj rlsThreeMinObj` satisfies the Polyak–Łojasiewicz inequality with `μ = 2, fStar = 1`.
-/
theorem isPolyakLojasiewicz_rlsThreeMin :
    TauCeti.IsPolyakLojasiewicz 2 1 (sumObj rlsThreeMinObj) (sumGrad rlsThreeMinGrad) := by
  rw [TauCeti.isPolyakLojasiewicz_iff]; refine ⟨zero_lt_two, fun x ↦ ?_⟩
  rw [sumObj_rlsThreeMinObj_eq, nodeVec2_norm_sq_three, sumGrad_rlsThreeMinGrad_apply,
    sumGrad_rlsThreeMinGrad_apply]
  exact ⟨by linarith [sq_nonneg (x 0 + x 1 - 1)], by linarith⟩

/-- For every `0 < m`, `sumObj rlsThreeMinObj` is not `m`-strongly convex on `univ`. -/
theorem not_strongConvexOn_rlsThreeMin {m : ℝ} (hm : 0 < m) :
    ¬ StrongConvexOn univ m (sumObj rlsThreeMinObj) := by
  have hfun : sumObj rlsThreeMinObj =
      fun x ↦ sumSaddle (rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2) x 0 := by
    ext x; simp [sumObj_apply, sumSaddle_apply]
  rw [hfun]; exact not_strongConvexOn_rlsThree_fst 0 hm

/-- Optimal set of `sumObj rlsThreeMinObj` is the non-singleton line `{x | x 0 + x 1 = 1}`. -/
theorem optSet_rlsThreeMin :
    optSet (sumObj rlsThreeMinObj) 1 = {x : NodeVec 2 | x 0 + x 1 = 1} := by
  ext x; rw [mem_optSet_iff, sumObj_rlsThreeMinObj_eq, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by linarith [sq_eq_zero_iff.1 (by linarith : (x 0 + x 1 - 1) ^ 2 = 0)],
    fun h ↦ by rw [h]; norm_num⟩

/-- The optimal set of `sumObj rlsThreeMinObj` is non-singleton. -/
theorem optSet_rlsThreeMin_nontrivial :
    ∃ x₁ x₂ : NodeVec 2, x₁ ≠ x₂ ∧
      x₁ ∈ optSet (sumObj rlsThreeMinObj) 1 ∧ x₂ ∈ optSet (sumObj rlsThreeMinObj) 1 := by
  refine ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], fun h ↦ ?_, ?_, ?_⟩
  · have h0 := congrArg (fun v : NodeVec 2 ↦ v 0) h; simp at h0
  · rw [optSet_rlsThreeMin, Set.mem_ofPred_eq]; simp
  · rw [optSet_rlsThreeMin, Set.mem_ofPred_eq]; simp

/-- At every optimal `xStar ∈ optSet (sumObj rlsThreeMinObj) 1`, the stacked local gradient has
heterogeneous non-zero norm `2 * √3`. -/
theorem norm_stackedGrad_rlsThreeMin_eq {xStar : NodeVec 2}
    (hx : xStar ∈ optSet (sumObj rlsThreeMinObj) 1) :
    ‖stackedGrad rlsThreeMinGrad (consensusLift 3 xStar)‖ = 2 * Real.sqrt 3 := by
  have hx_line : xStar 0 + xStar 1 = 1 := by rwa [optSet_rlsThreeMin, Set.mem_ofPred_eq] at hx
  have hst : stackedGrad rlsThreeMinGrad (consensusLift 3 xStar) =
      stackedGradX (rlsLocalGradX rlsThreeA rlsThreeB rlsThreeY₀)
        (consensusLift 3 xStar) (consensusLift 3 0) := by ext i; simp
  rw [hst]
  exact norm_stackedGradX_rlsThree_eq (by rw [primalEnvelope_rlsThree_eq, hx_line]; norm_num)
    (by rw [sumSaddle_rlsThree_eq, hx_line]; simp)

end ThreeNodeRLS

/-! ### 3. Fair Coin Infinite Product Space and Non-Degenerate Biased Oracles -/

section FairCoinAndPertOracle

/-- Fair coin probability distribution on `Bool`: `(1/2) δ_true + (1/2) δ_false`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
/-- Defining formula for `fairCoinMeasure`. -/
theorem fairCoinMeasure_def : fairCoinMeasure =
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

/-- `fairCoinMeasure` is a probability measure. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by simp [fairCoinMeasure_def, ENNReal.inv_two_add_inv_two]

/-- `fairCoinMeasure` satisfies `IsProbabilityMeasure`. -/
theorem isProbabilityMeasure_fairCoinMeasure :
    IsProbabilityMeasure fairCoinMeasure := inferInstance

/-- Exact expectation formula over `fairCoinMeasure`. -/
theorem integral_fairCoinMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : Bool → F) :
    ∫ b : Bool, φ b ∂fairCoinMeasure = (1 / 2 : ℝ) • φ true + (1 / 2 : ℝ) • φ false := by
  have hint : ∀ b : Bool, Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [fairCoinMeasure_def, integral_add_measure (hint true) (hint false), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat]

/-- Countable infinite product sample space `ℕ → Bool` for independent oracle draws. -/
abbrev coinSpace : Type := ℕ → Bool

/-- Countable product probability measure `Measure.infinitePi (fun _ ↦ fairCoinMeasure)`. -/
noncomputable def coinMeasure : Measure coinSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure)
/-- Defining formula for `coinMeasure`. -/
theorem coinMeasure_def :
    coinMeasure = Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure) := by rfl

/-- `coinMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure := by
  rw [coinMeasure_def]; infer_instance

/-- `coinMeasure` satisfies `IsProbabilityMeasure`. -/
theorem isProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure := inferInstance

/-- Coordinate projection random draw `ω ↦ ω k` on `coinSpace`. -/
def coinDraw (k : ℕ) (ω : coinSpace) : Bool := ω k
/-- Defining formula for `coinDraw`. -/
theorem coinDraw_def (k : ℕ) : coinDraw k = fun ω : coinSpace ↦ ω k := by rfl
/-- Evaluation of `coinDraw`. -/
@[simp, grind =] theorem coinDraw_apply (k : ℕ) (ω : coinSpace) : coinDraw k ω = ω k := by rfl

/-- Each coordinate draw `coinDraw k` is measurable. -/
theorem measurable_coinDraw (k : ℕ) : Measurable (coinDraw k) := by
  rw [coinDraw_def]; exact measurable_pi_apply k

/-- The coordinate draws `coinDraw` are mutually independent under `coinMeasure`. -/
theorem iIndepFun_coinDraw : ProbabilityTheory.iIndepFun coinDraw coinMeasure := by
  rw [coinMeasure_def, show coinDraw = fun k (ω : coinSpace) ↦ (id : Bool → Bool) (ω k) from rfl]
  exact ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id

/-- Each coordinate draw `coinDraw k` has marginal law `fairCoinMeasure` under `coinMeasure`. -/
theorem map_coinDraw_coinMeasure (k : ℕ) :
    Measure.map (coinDraw k) coinMeasure = fairCoinMeasure := by
  rw [coinMeasure_def, coinDraw_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ fairCoinMeasure) k

/-- Deterministic additive bias oracle wrapper `x ↦ g x + vBias`. -/
def detPertOracle {α F : Type*} [Add F] (g : α → F) (vBias : F) (x : α) : F := g x + vBias
/-- Defining formula for `detPertOracle`. -/
theorem detPertOracle_def {α F : Type*} [Add F] (g : α → F) (vBias : F) :
    detPertOracle g vBias = fun x ↦ g x + vBias := by rfl
/-- Evaluation of `detPertOracle`. -/
@[simp, grind =] theorem detPertOracle_apply {α F : Type*} [Add F] (g : α → F) (vBias : F)
    (x : α) : detPertOracle g vBias x = g x + vBias := by rfl

/-- `detPertOracle g vBias` is a deterministic `‖vBias‖`-biased oracle for `g`. -/
theorem isDetBiasedOracle_detPertOracle {α F : Type*} [NormedAddCommGroup F]
    (g : α → F) (vBias : F) : IsDetBiasedOracle ‖vBias‖ g (detPertOracle g vBias) :=
  ⟨norm_nonneg vBias, fun x ↦ by simp⟩

/-- Rademacher-plus-bias additive stochastic oracle wrapper on any normed space:
`pertOracle g vBias vNoise x b = g x + vBias + (if b then vNoise else -vNoise)`. -/
def pertOracle {α F : Type*} [Add F] [Neg F] (g : α → F) (vBias vNoise : F)
    (x : α) (b : Bool) : F :=
  g x + vBias + (if b then vNoise else -vNoise)
/-- Defining formula for `pertOracle`. -/
theorem pertOracle_def {α F : Type*} [Add F] [Neg F] (g : α → F) (vBias vNoise : F) :
    pertOracle g vBias vNoise = fun x b ↦ g x + vBias + (if b then vNoise else -vNoise) := by
  rfl
/-- Evaluation of `pertOracle`. -/
@[simp, grind =] theorem pertOracle_apply {α F : Type*} [Add F] [Neg F] (g : α → F)
    (vBias vNoise : F) (x : α) (b : Bool) :
    pertOracle g vBias vNoise x b = g x + vBias + (if b then vNoise else -vNoise) := by rfl

/-- Expectation of `pertOracle g vBias vNoise x` under `fairCoinMeasure` equals `g x + vBias`. -/
theorem integral_pertOracle_fairCoinMeasure {α F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (g : α → F) (vBias vNoise : F) (x : α) :
    ∫ b : Bool, pertOracle g vBias vNoise x b ∂fairCoinMeasure = g x + vBias := by
  rw [integral_fairCoinMeasure]
  simp only [pertOracle_apply, ↓reduceIte, Bool.false_eq_true, smul_add, smul_neg]; module

/-- `pertOracle g vBias vNoise` is a `(‖vBias‖, ‖vNoise‖²)`-biased stochastic gradient oracle for
`g` under `fairCoinMeasure`. -/
theorem isBiasedGradOracle_pertOracle {α F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : α → F) (vBias vNoise : F) :
    IsBiasedGradOracle ‖vBias‖ ‖vNoise‖ g fairCoinMeasure (pertOracle g vBias vNoise) := by
  refine ⟨norm_nonneg vBias, norm_nonneg vNoise, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
      (‖g x + vBias‖ + ‖vNoise‖) (Eventually.of_forall fun b ↦ ?_)
    rw [pertOracle_apply]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (by split_ifs <;> simp))
  · rw [integral_pertOracle_fairCoinMeasure, add_sub_cancel_left]
  · simp_rw [integral_pertOracle_fairCoinMeasure]
    have hnorm : ∀ b : Bool, ‖pertOracle g vBias vNoise x b - (g x + vBias)‖ ^ 2 =
        ‖vNoise‖ ^ 2 := fun b ↦ by rw [pertOracle_apply, add_sub_cancel_left]; cases b <;> simp
    simp_rw [hnorm]; rw [integral_const, probReal_univ, one_smul]

/-- Non-degeneracy wrapper: when `vBias ≠ 0` and `vNoise ≠ 0`, `pertOracle` yields strictly
positive bias `0 < ‖vBias‖` and strictly positive noise `0 < ‖vNoise‖`. -/
theorem isBiasedGradOracle_pertOracle_pos {α F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (g : α → F) {vBias vNoise : F}
    (hBias : vBias ≠ 0) (hNoise : vNoise ≠ 0) :
    0 < ‖vBias‖ ∧ 0 < ‖vNoise‖ ∧
      IsBiasedGradOracle ‖vBias‖ ‖vNoise‖ g fairCoinMeasure (pertOracle g vBias vNoise) :=
  ⟨norm_pos_iff.mpr hBias, norm_pos_iff.mpr hNoise, isBiasedGradOracle_pertOracle g vBias vNoise⟩

/-- Joint strong measurability of `Function.uncurry (pertOracle g vBias vNoise)`. -/
theorem stronglyMeasurable_pertOracle {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {g : α → F} (hg : StronglyMeasurable g) (vBias vNoise : F) :
    StronglyMeasurable (Function.uncurry (pertOracle g vBias vNoise)) :=
  ((hg.comp_measurable measurable_fst).add stronglyMeasurable_const).add
    ((StronglyMeasurable.of_discrete
      (f := fun b : Bool ↦ if b then vNoise else -vNoise)).comp_measurable measurable_snd)

end FairCoinAndPertOracle

/-! ### 4. Joint End-to-End Instantiations on the Non-Degenerate 3-Node RLS Instance -/

section EndToEndWitnesses

/-- Concrete non-zero bias perturbation vector in `NetSpace 3 (NodeVec 2)` with norm `1 / 2`. -/
noncomputable def rlsThreeBiasVec : NetSpace 3 (NodeVec 2) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then WithLp.toLp 2 ![1 / 2, 0] else 0
/-- Defining formula for `rlsThreeBiasVec`. -/
theorem rlsThreeBiasVec_def : rlsThreeBiasVec =
    WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then WithLp.toLp 2 ![1 / 2, 0] else 0 := by rfl
/-- Coordinate evaluation of `rlsThreeBiasVec`. -/
@[simp, grind =] theorem rlsThreeBiasVec_apply (i : Fin 3) :
    rlsThreeBiasVec i = if i = 0 then WithLp.toLp 2 ![1 / 2, 0] else 0 := by rfl

/-- `‖rlsThreeBiasVec‖ = 1 / 2 > 0`. -/
theorem norm_rlsThreeBiasVec : ‖rlsThreeBiasVec‖ = 1 / 2 :=
  (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1
    (by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, nodeVec2_norm_sq_three]; simp)

/-- Concrete non-zero noise perturbation vector in `NetSpace 3 (NodeVec 2)` with norm `1`. -/
noncomputable def rlsThreeNoiseVec : NetSpace 3 (NodeVec 2) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then WithLp.toLp 2 ![1, 0] else 0
/-- Defining formula for `rlsThreeNoiseVec`. -/
theorem rlsThreeNoiseVec_def : rlsThreeNoiseVec =
    WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then WithLp.toLp 2 ![1, 0] else 0 := by rfl
/-- Coordinate evaluation of `rlsThreeNoiseVec`. -/
@[simp, grind =] theorem rlsThreeNoiseVec_apply (i : Fin 3) :
    rlsThreeNoiseVec i = if i = 0 then WithLp.toLp 2 ![1, 0] else 0 := by rfl

/-- `‖rlsThreeNoiseVec‖ = 1 > 0`. -/
theorem norm_rlsThreeNoiseVec : ‖rlsThreeNoiseVec‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    (by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, nodeVec2_norm_sq_three]; simp)

/-- Joint end-to-end instantiation of deterministic decentralized PL convergence on the 3-node
rank-deficient RLS minimization slice with disconnected Metropolis weights and `δ = 1 / 2 > 0`. -/
theorem witness_main_theorem_det :
    let L := rlsLipXX rlsThreeA; let f := rlsThreeMinObj; let g := rlsThreeMinGrad
    let μ : ℝ := 2; let fStar : ℝ := 1; let δ := ‖rlsThreeBiasVec‖
    let gTil := detPertOracle (stackedGrad g) rlsThreeBiasVec
    let W := fun k ↦ metropolisMatrix (lazyPeriodicGraphFinThree k)
    let τ : ℕ := 2; let lam : ℝ := 1 / 144; let δ' : ℝ := 1; let ε : ℝ := 1 / 10
    let X₀ : NetSpace 3 (NodeVec 2) := 0; let Gopt : ℝ := 2 * Real.sqrt 3
    let γ := (globalLip L)⁻¹; let gap := stackedObj f (consensusProj X₀) - (3 : ℝ) * fStar
    let D := detConsensusBound L μ δ δ' γ gap Gopt; let T_step := commSteps τ lam D δ'
    let N := gradSteps (globalLip L) μ (sumObj f (netAvg X₀) - fStar) ε
    let X := dgdConsensus W gTil γ (fun _ ↦ T_step) X₀
    (∀ k : ℕ, ¬ (lazyPeriodicGraphFinThree k).Connected) ∧
      (∀ m : ℝ, 0 < m → ¬ StrongConvexOn univ m (sumObj f)) ∧
      (∃ x₁ x₂ : NodeVec 2, x₁ ≠ x₂ ∧ x₁ ∈ optSet (sumObj f) fStar ∧
        x₂ ∈ optSet (sumObj f) fStar) ∧ 0 < δ ∧
      (∀ k : ℕ, ‖X k - consensusProj (X k)‖ ≤ Real.sqrt δ') ∧
      (∀ k : ℕ, sumObj f (netAvg (X k)) - fStar ≤
        (1 - μ / globalLip L) ^ k * (sumObj f (netAvg X₀) - fStar) +
          (δ + localLip L * Real.sqrt δ') ^ 2 / (2 * μ * (3 : ℝ))) ∧
      sumObj f (netAvg (X N)) - fStar ≤
        ε + (δ + localLip L * Real.sqrt δ') ^ 2 / (2 * μ * (3 : ℝ)) ∧
      ‖X N - consensusProj (X N)‖ ≤ Real.sqrt δ' := by
  intro L f g μ fStar δ gTil W τ lam δ' ε X₀ Gopt γ gap D T_step N X
  exact ⟨not_connected_lazyPeriodicGraphFinThree, fun _ hm ↦ not_strongConvexOn_rlsThreeMin hm,
    optSet_rlsThreeMin_nontrivial, by dsimp only [δ]; rw [norm_rlsThreeBiasVec]; norm_num,
    theorem_main_theorem_det isLocalSmoothFamily_rlsThreeMin isPolyakLojasiewicz_rlsThreeMin
      (isDetBiasedOracle_detPertOracle _ rlsThreeBiasVec)
      isMixingMatrixSeq_metropolis_lazyPeriodicGraphFinThree
      (by norm_num) (by norm_num) (consensusSubspace 3 (NodeVec 2)).zero_mem
      fun xStar hxStar ↦ (norm_stackedGrad_rlsThreeMin_eq hxStar).le⟩

/-- Joint end-to-end instantiation of stochastic decentralized PL convergence on the 3-node
rank-deficient RLS minimization slice with disconnected Metropolis weights, product measure
`coinMeasure`, `δ = 1 / 2 > 0`, and `σ = 1 > 0`. -/
theorem witness_main_theorem_stoch :
    let L := rlsLipXX rlsThreeA; let f := rlsThreeMinObj; let g := rlsThreeMinGrad
    let μ : ℝ := 2; let fStar : ℝ := 1; let δ := ‖rlsThreeBiasVec‖; let σ := ‖rlsThreeNoiseVec‖
    let gTil := pertOracle (stackedGrad g) rlsThreeBiasVec rlsThreeNoiseVec
    let W := fun k ↦ metropolisMatrix (lazyPeriodicGraphFinThree k)
    let τ : ℕ := 2; let lam : ℝ := 1 / 144; let δ' : ℝ := 1; let ε : ℝ := 1 / 10
    let X₀ : NetSpace 3 (NodeVec 2) := 0; let Gopt : ℝ := 2 * Real.sqrt 3
    let γ := (globalLip L)⁻¹; let gap := stackedObj f (consensusProj X₀) - (3 : ℝ) * fStar
    let ΔSq := stochInexactSq (localLip L) δ' σ δ
    let D_val := stochConsensusBound L μ δ' ΔSq γ gap Gopt
    let T_step := commSteps τ lam D_val δ'
    let N := gradSteps (globalLip L) μ (sumObj f (netAvg X₀) - fStar) ε
    let X := stochDgdConsensus W gTil γ (fun _ ↦ T_step) X₀ coinDraw
    (∀ k : ℕ, ¬ (lazyPeriodicGraphFinThree k).Connected) ∧
      (∀ m : ℝ, 0 < m → ¬ StrongConvexOn univ m (sumObj f)) ∧
      (∃ x₁ x₂ : NodeVec 2, x₁ ≠ x₂ ∧ x₁ ∈ optSet (sumObj f) fStar ∧
        x₂ ∈ optSet (sumObj f) fStar) ∧ 0 < δ ∧ 0 < σ ∧
      (∀ k : ℕ, ∫ ω, ‖X k ω - consensusProj (X k ω)‖ ^ 2 ∂coinMeasure ≤ δ') ∧
      (∀ k : ℕ, ∫ ω, ‖X k ω - consensusProj (X k ω)‖ ∂coinMeasure ≤ Real.sqrt δ') ∧
      ∫ ω, sumObj f (netAvg (X N ω)) ∂coinMeasure - fStar ≤ ε + ΔSq / (2 * μ * (3 : ℝ)) ∧
      ∫ ω, ‖X N ω - consensusProj (X N ω)‖ ^ 2 ∂coinMeasure ≤ δ' := by
  intro L f g μ fStar δ σ gTil W τ lam δ' ε X₀ Gopt γ gap ΔSq D_val T_step N X
  have hgTil := stronglyMeasurable_pertOracle
    isLocalSmoothFamily_rlsThreeMin.hasLipschitzGrad_stackedObj.continuous_grad.stronglyMeasurable
    rlsThreeBiasVec rlsThreeNoiseVec
  exact ⟨not_connected_lazyPeriodicGraphFinThree, fun _ hm ↦ not_strongConvexOn_rlsThreeMin hm,
    optSet_rlsThreeMin_nontrivial, by dsimp only [δ]; rw [norm_rlsThreeBiasVec]; norm_num,
    by dsimp only [σ]; rw [norm_rlsThreeNoiseVec]; norm_num,
    theorem_main_theorem_stoch isLocalSmoothFamily_rlsThreeMin isPolyakLojasiewicz_rlsThreeMin
      (isBiasedGradOracle_pertOracle (stackedGrad g) rlsThreeBiasVec rlsThreeNoiseVec) hgTil
      isMixingMatrixSeq_metropolis_lazyPeriodicGraphFinThree (by norm_num) (by norm_num)
      (consensusSubspace 3 (NodeVec 2)).zero_mem
      (fun xStar hxStar ↦ (norm_stackedGrad_rlsThreeMin_eq hxStar).le)
      iIndepFun_coinDraw measurable_coinDraw map_coinDraw_coinMeasure⟩

/-- Joint end-to-end instantiation of deterministic decentralized MGDA on the 3-node
rank-deficient RLS saddle problem with singular Hessians, non-strongly-convex/non-strongly-concave
slices, disconnected Metropolis weights, non-singleton primal optimal set, and `δ = 1 / 2 > 0`. -/
theorem witness_main_theorem_sp_det :
    let Lxx := rlsLipXX rlsThreeA; let Lxy := rlsLipXY rlsThreeA rlsThreeB
    let Lyx := rlsLipYX rlsThreeA rlsThreeB; let Lyy := rlsLipYY rlsThreeB 2
    let φ := rlsLocalObj rlsThreeA rlsThreeB rlsThreeY₀ 2
    let gx := rlsLocalGradX rlsThreeA rlsThreeB rlsThreeY₀
    let gy := rlsLocalGradY rlsThreeA rlsThreeB rlsThreeY₀ 2
    let μx : ℝ := 2; let μy : ℝ := 2; let δ := ‖rlsThreeBiasVec‖
    let gxTil : NetSpace 3 (NodeVec 2) → NetSpace 3 (NodeVec 2) → NetSpace 3 (NodeVec 2) :=
      fun X Y ↦ stackedGradX gx X Y + rlsThreeBiasVec
    let gyTil : NetSpace 3 (NodeVec 2) → NetSpace 3 (NodeVec 2) → NetSpace 3 (NodeVec 2) :=
      fun X Y ↦ stackedGradY gy X Y + rlsThreeBiasVec
    let W := fun k ↦ metropolisMatrix (lazyPeriodicGraphFinThree k)
    let τ : ℕ := 2; let lam : ℝ := 1 / 144
    let δ'x : ℝ := 1; let δ'y : ℝ := 1; let εx : ℝ := 1 / 10; let εy : ℝ := 1 / 10
    let X₀ : NetSpace 3 (NodeVec 2) := 0; let Y₀ : NetSpace 3 (NodeVec 2) := 0
    let Gx_opt : ℝ := 2 * Real.sqrt 3; let Gy_opt : ℝ := 2 * Real.sqrt 3
    let f := primalEnvelope (sumSaddle φ); let fStar := sInf (Set.range f)
    let Lx := saddleEnvelopeLip Lxx Lxy Lyx μy; let γx := Lx⁻¹; let γy := (globalLip Lyy)⁻¹
    let Δy := detSaddleDeltaY Lyx Lyy δ δ'x δ'y
    let Δx := detSaddleDeltaX 3 Lxx Lxy μy δ δ'x δ'y εy Δy
    let gap_x0 := f (netAvg X₀) - fStar
    let gap_y0 := f (netAvg X₀) - sumSaddle φ (netAvg X₀) (netAvg Y₀)
    let gap_y := detInnerGapBound 3 Lxx Lxy Lyx Lyy μx μy γx εy Δx Δy gap_x0 gap_y0
    let D_Y := detInnerConsensusBound 3 Lxx Lxy Lyx Lyy μx μy δ δ'x δ'y γx γy εy Δx Δy
      gap_x0 gap_y0 Gy_opt
    let D_X := detOuterConsensusBound 3 Lxx Lxy Lyx μx μy δ'x γx Δx gap_x0 Gx_opt
    let Nx := gradSteps Lx μx gap_x0 εx; let Ny := gradSteps (globalLip Lyy) μy gap_y εy
    let Tx := commSteps τ lam D_X δ'x; let Ty := commSteps τ lam D_Y δ'y
    let X_out := (mgdaIterDet W gxTil gyTil γx γy Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀ Nx).1
    let Y_out := mgdaFinalDualDet W gxTil gyTil γx γy Nx Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀
    (∀ k : ℕ, ¬ (lazyPeriodicGraphFinThree k).Connected) ∧
      (rlsHessX rlsThreeA).det = 0 ∧ (rlsHessY rlsThreeB 2).det = 0 ∧
      (∀ y : NodeVec 2, ∀ m : ℝ, 0 < m → ¬ StrongConvexOn univ m (fun x ↦ sumSaddle φ x y)) ∧
      (∀ x : NodeVec 2, ∀ m : ℝ, 0 < m → ¬ StrongConcaveOn univ m (fun y ↦ sumSaddle φ x y)) ∧
      (∃ x₁ x₂ : NodeVec 2, x₁ ≠ x₂ ∧ x₁ ∈ optSet f fStar ∧ x₂ ∈ optSet f fStar) ∧ 0 < δ ∧
      (f (netAvg X_out) - fStar ≤ εx + Δx ^ 2 / (2 * μx * (3 : ℝ)) ∧
        ‖X_out - consensusProj X_out‖ ≤ Real.sqrt δ'x) ∧
      (f (netAvg X_out) - sumSaddle φ (netAvg X_out) (netAvg Y_out) ≤
        εy + Δy ^ 2 / (2 * μy * (3 : ℝ)) ∧
        ‖Y_out - consensusProj Y_out‖ ≤ Real.sqrt δ'y) := by
  intro Lxx Lxy Lyx Lyy φ gx gy μx μy δ gxTil gyTil W τ lam δ'x δ'y εx εy X₀ Y₀ Gx_opt Gy_opt
    f fStar Lx γx γy Δy Δx gap_x0 gap_y0 gap_y D_Y D_X Nx Ny Tx Ty X_out Y_out
  have hfStar : fStar = 1 := sInf_range_primalEnvelope_rlsThree
  have hOracleX :
      IsDetBiasedOracle δ (Function.uncurry (stackedGradX gx)) (Function.uncurry gxTil) :=
    isDetBiasedOracle_detPertOracle (Function.uncurry (stackedGradX gx)) rlsThreeBiasVec
  have hOracleY :
      IsDetBiasedOracle δ (Function.uncurry (stackedGradY gy)) (Function.uncurry gyTil) :=
    isDetBiasedOracle_detPertOracle (Function.uncurry (stackedGradY gy)) rlsThreeBiasVec
  have hGx_opt : ∀ xStar ∈ optSet f fStar, ∀ yStar : NodeVec 2,
      sumSaddle φ xStar yStar = fStar →
        ‖stackedGradX gx (consensusLift 3 xStar) (consensusLift 3 yStar)‖ ≤ Gx_opt := by
    intro xStar hxStar yStar hyStar; rw [hfStar] at hxStar hyStar
    exact (norm_stackedGradX_rlsThree_eq (mem_optSet_iff.mp hxStar) hyStar).le
  have hGy_opt : ∀ xStar ∈ optSet f fStar, ∀ yStar : NodeVec 2,
      sumSaddle φ xStar yStar = fStar →
        ‖stackedGradY gy (consensusLift 3 xStar) (consensusLift 3 yStar)‖ ≤ Gy_opt := by
    intro xStar hxStar yStar hyStar; rw [hfStar] at hxStar hyStar
    exact (norm_stackedGradY_rlsThree_eq (mem_optSet_iff.mp hxStar) hyStar).le
  have hmain := theorem_main_theorem_sp_det
    isLocalBlockSmoothFamily_rlsThree isTwoSidedPL_rlsThree
    hOracleX hOracleY isMixingMatrixSeq_metropolis_lazyPeriodicGraphFinThree
    (by norm_num : (0 : ℝ) < δ'x) (by norm_num : (0 : ℝ) < δ'y)
    (by norm_num : (0 : ℝ) < εx) (by norm_num : (0 : ℝ) < εy)
    (consensusSubspace 3 (NodeVec 2)).zero_mem (consensusSubspace 3 (NodeVec 2)).zero_mem
    hGx_opt hGy_opt
  exact ⟨not_connected_lazyPeriodicGraphFinThree, det_rlsHessX_rlsThree.1,
    det_rlsHessY_rlsThree.1, fun y _ hm ↦ not_strongConvexOn_rlsThree_fst y hm,
    fun x _ hm ↦ not_strongConcaveOn_rlsThree_snd x hm,
    by simpa only [hfStar] using optSet_primalEnvelope_rlsThree_nontrivial,
    by dsimp only [δ]; rw [norm_rlsThreeBiasVec]; norm_num, hmain.1, hmain.2⟩

end EndToEndWitnesses

end Papers.arxiv_2210_03810
