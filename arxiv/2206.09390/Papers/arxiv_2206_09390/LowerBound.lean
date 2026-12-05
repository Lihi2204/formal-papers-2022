module

public import Papers.arxiv_2206_09390.CesaroLimit

import PaperLib.Probability.MarkovChain.OcinneidePerturbation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Minimax Lower Bound for Deterministic Finite-Memory Bias Estimation

Unconditional proof of the Leighton–Rivest minimax quadratic risk lower bound
$R(S) \ge \frac{1}{256 S}$ for deterministic $S$-state Bernoulli bias estimation procedures
(`arXiv:2206.09390v1`, Section 1, lines 114 & 135–140), via Bernstein arborescence polynomials,
Fisher information integration on $[1/4, 3/4]$, and uniform $\delta \to 0^+$ passage.

## Main declarations

* `Papers.arxiv_2206_09390.exists_asymptoticRisk_ge_inv`: every deterministic $S$-state
  estimation procedure ($S \ge 1$) incurs asymptotic risk at least $\frac{1}{256 S}$ at some
  $\theta \in [0, 1]$.
* `Papers.arxiv_2206_09390.minimaxRisk_ge_inv`: Leighton–Rivest minimax lower bound
  $R(S) \ge \frac{1}{256 S}$ for all $S \ge 1$.
* `Papers.arxiv_2206_09390.minimaxRisk_ge_inv_sq`: $R(S) \ge \frac{1}{64 S^2}$ for all $S \ge 1$.

## Source correspondence

`estimation_colt.tex` (`arXiv:2206.09390v1`):
* Section 1 (lines 114 & 135–140, citing Leighton & Rivest 1986): `exists_asymptoticRisk_ge_inv`,
  `minimaxRisk_ge_inv`, `minimaxRisk_ge_inv_sq`.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2206_09390
/-! ### 3. Bernstein Tree Polynomials, Fisher Information, and Minimax Lower Bound -/

private noncomputable def bernsteinBasis (m k : ℕ) (θ : ℝ) : ℝ :=
  θ ^ k * (1 - θ) ^ (m - k)

private noncomputable def bernsteinBasisDeriv (m k : ℕ) (θ : ℝ) : ℝ :=
  bernsteinBasis m k θ * (((k : ℝ) - (m : ℝ) * θ) / (θ * (1 - θ)))

private lemma hasDerivAt_bernsteinBasis {m k : ℕ} (hk : k ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (bernsteinBasis m k) (bernsteinBasisDeriv m k θ) θ := by
  have hθ0 : θ ≠ 0 := hθ.1.ne'
  have h1θ0 : 1 - θ ≠ 0 := by linarith [hθ.2]
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * θ ^ (k - 1)) θ := hasDerivAt_pow k θ
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (m - k))
      ((((m - k : ℕ) : ℝ) * (1 - θ) ^ (m - k - 1)) * (-1)) θ :=
    (hasDerivAt_pow (m - k) (1 - θ)).comp θ hsub
  refine (h1.fun_mul h2).congr_deriv ?_
  dsimp [bernsteinBasisDeriv, bernsteinBasis]; rw [Nat.cast_sub hk]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero, zero_mul, zero_sub, pow_zero, one_mul, Nat.sub_zero]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hpow_m : (1 - θ) ^ m = (1 - θ) ^ (m - 1) * (1 - θ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
      rw [hpow_m]; field_simp [hθ0, h1θ0]; ring
  · have hpow_k : θ ^ k = θ ^ (k - 1) * θ := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
    rcases eq_or_lt_of_le hk with rfl | hkm
    · simp [hpow_k]; field_simp [hθ0, h1θ0]
    · have hpow_mk : (1 - θ) ^ (m - k) = (1 - θ) ^ (m - k - 1) * (1 - θ) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt hkm), pow_succ]
      rw [hpow_k, hpow_mk]; field_simp [hθ0, h1θ0]; ring

private lemma hasDerivAt_bernsteinBasisDeriv {m k : ℕ} (hk : k ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (bernsteinBasisDeriv m k)
      (bernsteinBasis m k θ *
        ((((k : ℝ) - (m : ℝ) * θ) / (θ * (1 - θ))) ^ 2 -
          ((k : ℝ) / θ ^ 2 + ((m : ℝ) - (k : ℝ)) / (1 - θ) ^ 2))) θ := by
  have hθ0 : θ ≠ 0 := hθ.1.ne'
  have h1θ0 : 1 - θ ≠ 0 := by linarith [hθ.2]
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)).congr_deriv (by ring)
  have hnum : HasDerivAt (fun t : ℝ ↦ (k : ℝ) - (m : ℝ) * t) (-(m : ℝ)) θ :=
    ((hasDerivAt_const θ (k : ℝ)).fun_sub ((hasDerivAt_id θ).const_mul (m : ℝ))).congr_deriv
      (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * θ) θ :=
    ((hasDerivAt_id θ).fun_mul hsub).congr_deriv (by simp; ring)
  refine ((hasDerivAt_bernsteinBasis hk hθ).fun_mul
    (hnum.fun_div hden (mul_ne_zero hθ0 h1θ0))).congr_deriv ?_
  dsimp [bernsteinBasisDeriv]; field_simp [hθ0, h1θ0]; ring

private lemma prod_affine_eq_bernstein {ι : Type*} [DecidableEq ι] (E : Finset ι)
    (a b : ι → ℝ) (p : ℝ) :
    ∏ x ∈ E, (p * a x + (1 - p) * b x) =
      ∑ k ∈ Finset.range (E.card + 1),
        (∑ T ∈ E.powerset.filter (fun T ↦ T.card = k),
          (∏ x ∈ T, a x) * (∏ x ∈ E \ T, b x)) * bernsteinBasis E.card k p := by
  rw [Finset.prod_add]
  have hrew : ∑ T ∈ E.powerset,
      (∏ x ∈ T, p * a x) * (∏ x ∈ E \ T, (1 - p) * b x) =
      ∑ T ∈ E.powerset,
        ((∏ x ∈ T, a x) * (∏ x ∈ E \ T, b x)) * bernsteinBasis E.card T.card p := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]
    dsimp [bernsteinBasis]; ring
  rw [hrew, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (E.card + 1))
    (fun T hT ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]

private lemma restartMat_affine {S : ℕ} (proc : EstimationProcedure S) (δ θ : ℝ)
    (x y : ReachState proc) :
    restartMat proc δ θ x y =
      (1 - θ) * restartMat proc δ 0 x y + θ * restartMat proc δ 1 x y := by
  classical
  simp only [restartMat_def, restrictMat_def, transitionMatrix_apply]
  by_cases hy : y = sInitReach proc
  · subst hy
    by_cases h0 : proc.update x.1 false = (sInitReach proc).1 <;>
      by_cases h1 : proc.update x.1 true = (sInitReach proc).1 <;>
      simp [h0, h1] <;> ring
  · by_cases h0 : proc.update x.1 false = y.1 <;>
      by_cases h1 : proc.update x.1 true = y.1 <;>
      simp [h0, h1, hy] <;> ring

private noncomputable def treeBernsteinA {S : ℕ} (proc : EstimationProcedure S) (δ : ℝ)
    (r : ReachState proc) (k : ℕ) : ℝ := by
  classical
  let E := (Finset.univ : Finset (ReachState proc)).erase r
  exact ∑ f : {f : ReachState proc → ReachState proc // Matrix.IsInArborescence r f},
    ∑ T ∈ E.powerset.filter (fun T ↦ T.card = k),
      (∏ x ∈ T, restartMat proc δ 1 x (f.1 x)) *
        (∏ x ∈ E \ T, restartMat proc δ 0 x (f.1 x))

private lemma treeBernsteinA_nonneg {S : ℕ} (proc : EstimationProcedure S) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (r : ReachState proc) (k : ℕ) :
    0 ≤ treeBernsteinA proc δ r k := by
  classical
  have hQ0 := isStochasticMatrix_restartMat proc hδ ⟨le_rfl, zero_le_one⟩
  have hQ1 := isStochasticMatrix_restartMat proc hδ ⟨zero_le_one, le_rfl⟩
  dsimp [treeBernsteinA]
  exact Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun T _ ↦
    mul_nonneg (Finset.prod_nonneg fun x _ ↦ hQ1.1 x (f.1 x))
      (Finset.prod_nonneg fun x _ ↦ hQ0.1 x (f.1 x))

private lemma treeWeightSum_restartMat_eq {S : ℕ} (proc : EstimationProcedure S) (δ θ : ℝ)
    (r : ReachState proc) :
    Matrix.treeWeightSum (restartMat proc δ θ) r =
      ∑ k ∈ Finset.range (Fintype.card (ReachState proc)),
        treeBernsteinA proc δ r k *
          bernsteinBasis (Fintype.card (ReachState proc) - 1) k θ := by
  classical
  set m := Fintype.card (ReachState proc) - 1
  have hm_succ : m + 1 = Fintype.card (ReachState proc) :=
    Nat.sub_add_cancel (card_reachState_pos proc)
  let E := (Finset.univ : Finset (ReachState proc)).erase r
  have hE_card : E.card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  rw [Matrix.treeWeightSum_def, ← hm_succ]
  simp_rw [Matrix.arborescenceWeight_def, treeBernsteinA, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hrew : ∏ x ∈ E, restartMat proc δ θ x (f.1 x) =
      ∏ x ∈ E, (θ * restartMat proc δ 1 x (f.1 x) + (1 - θ) * restartMat proc δ 0 x (f.1 x)) :=
    Finset.prod_congr rfl fun x _ ↦ by rw [restartMat_affine proc δ θ x (f.1 x)]; ring
  rw [hrew, prod_affine_eq_bernstein, hE_card]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]

private noncomputable def treeBernsteinB {S : ℕ} (proc : EstimationProcedure S) (δ : ℝ)
    (k : ℕ) : ℝ :=
  ∑ r : ReachState proc, treeBernsteinA proc δ r k

private noncomputable def treePoly {S : ℕ} (proc : EstimationProcedure S) (δ : ℝ)
    (r : ReachState proc) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Fintype.card (ReachState proc)),
    treeBernsteinA proc δ r k * bernsteinBasis (Fintype.card (ReachState proc) - 1) k θ

private noncomputable def treePolyDeriv {S : ℕ} (proc : EstimationProcedure S) (δ : ℝ)
    (r : ReachState proc) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Fintype.card (ReachState proc)),
    treeBernsteinA proc δ r k * bernsteinBasisDeriv (Fintype.card (ReachState proc) - 1) k θ

private noncomputable def totalTreePoly {S : ℕ} (proc : EstimationProcedure S) (δ θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Fintype.card (ReachState proc)),
    treeBernsteinB proc δ k * bernsteinBasis (Fintype.card (ReachState proc) - 1) k θ

private noncomputable def totalTreePolyDeriv {S : ℕ} (proc : EstimationProcedure S) (δ θ : ℝ) :
    ℝ :=
  ∑ k ∈ Finset.range (Fintype.card (ReachState proc)),
    treeBernsteinB proc δ k * bernsteinBasisDeriv (Fintype.card (ReachState proc) - 1) k θ

private noncomputable def totalTreePolySecondDeriv {S : ℕ} (proc : EstimationProcedure S)
    (δ θ : ℝ) : ℝ :=
  let m := Fintype.card (ReachState proc) - 1
  ∑ k ∈ Finset.range (Fintype.card (ReachState proc)),
    treeBernsteinB proc δ k *
      (bernsteinBasis m k θ *
        ((((k : ℝ) - (m : ℝ) * θ) / (θ * (1 - θ))) ^ 2 -
          ((k : ℝ) / θ ^ 2 + ((m : ℝ) - (k : ℝ)) / (1 - θ) ^ 2)))

private noncomputable def logTotalTreeDeriv {S : ℕ} (proc : EstimationProcedure S) (δ θ : ℝ) : ℝ :=
  totalTreePolyDeriv proc δ θ / totalTreePoly proc δ θ

private noncomputable def logTotalTreeSecondDeriv {S : ℕ} (proc : EstimationProcedure S)
    (δ θ : ℝ) : ℝ :=
  (totalTreePolySecondDeriv proc δ θ * totalTreePoly proc δ θ -
    totalTreePolyDeriv proc δ θ * totalTreePolyDeriv proc δ θ) /
    totalTreePoly proc δ θ ^ 2

private noncomputable def restartMeanEst {S : ℕ} (proc : EstimationProcedure S) (δ θ : ℝ) : ℝ :=
  ∑ r : ReachState proc, (treePoly proc δ r θ / totalTreePoly proc δ θ) * proc.est r.1

private noncomputable def restartMeanEstDeriv {S : ℕ} (proc : EstimationProcedure S) (δ θ : ℝ) :
    ℝ :=
  ∑ r : ReachState proc,
    ((treePolyDeriv proc δ r θ * totalTreePoly proc δ θ -
      treePoly proc δ r θ * totalTreePolyDeriv proc δ θ) /
      totalTreePoly proc δ θ ^ 2) * proc.est r.1

private lemma totalTreePoly_eq_sum {S : ℕ} (proc : EstimationProcedure S) (δ θ : ℝ) :
    totalTreePoly proc δ θ = ∑ r : ReachState proc, treePoly proc δ r θ := by
  dsimp [totalTreePoly, treePoly, treeBernsteinB]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul ..

private lemma totalTreePoly_pos {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < totalTreePoly proc δ θ := by
  rw [totalTreePoly_eq_sum]
  refine Finset.sum_pos' (fun r _ ↦ ?_) ⟨sInitReach proc, Finset.mem_univ _, ?_⟩
  · dsimp [treePoly]; rw [← treeWeightSum_restartMat_eq proc δ θ r]
    exact (Matrix.treeWeightSum_pos_of_isIrreducible (isIrreducible_restartMat proc hδ hθ) r).le
  · dsimp [treePoly]; rw [← treeWeightSum_restartMat_eq proc δ θ (sInitReach proc)]
    exact Matrix.treeWeightSum_pos_of_isIrreducible (isIrreducible_restartMat proc hδ hθ) _

private lemma hasDerivAt_treePoly {S : ℕ} (proc : EstimationProcedure S) (δ : ℝ)
    (r : ReachState proc) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (treePoly proc δ r) (treePolyDeriv proc δ r θ) θ :=
  HasDerivAt.fun_sum fun k hk ↦
    (hasDerivAt_bernsteinBasis
      (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)) hθ).const_mul (treeBernsteinA proc δ r k)

private lemma hasDerivAt_totalTreePoly {S : ℕ} (proc : EstimationProcedure S) (δ : ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (totalTreePoly proc δ) (totalTreePolyDeriv proc δ θ) θ :=
  HasDerivAt.fun_sum fun k hk ↦
    (hasDerivAt_bernsteinBasis
      (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)) hθ).const_mul (treeBernsteinB proc δ k)

private lemma hasDerivAt_totalTreePolyDeriv {S : ℕ} (proc : EstimationProcedure S) (δ : ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (totalTreePolyDeriv proc δ) (totalTreePolySecondDeriv proc δ θ) θ :=
  HasDerivAt.fun_sum fun k hk ↦
    (hasDerivAt_bernsteinBasisDeriv
      (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)) hθ).const_mul (treeBernsteinB proc δ k)

private lemma hasDerivAt_logTotalTreeDeriv {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (logTotalTreeDeriv proc δ) (logTotalTreeSecondDeriv proc δ θ) θ :=
  (hasDerivAt_totalTreePolyDeriv proc δ hθ).fun_div (hasDerivAt_totalTreePoly proc δ hθ)
    (totalTreePoly_pos proc hδ hθ).ne'

private lemma hasDerivAt_restartMeanEst {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (restartMeanEst proc δ) (restartMeanEstDeriv proc δ θ) θ :=
  HasDerivAt.fun_sum fun r _ ↦
    ((hasDerivAt_treePoly proc δ r hθ).fun_div (hasDerivAt_totalTreePoly proc δ hθ)
      (totalTreePoly_pos proc hδ hθ).ne').mul_const (proc.est r.1)

private lemma restartMeanEst_eq_sum {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    restartMeanEst proc δ θ = ∑ r : ReachState proc, restartStat proc hδ hθ r * proc.est r.1 := by
  dsimp [restartMeanEst]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
  rw [Matrix.stationary_eq_treeWeightSum_div
    (isStochasticMatrix_restartMat proc hδ ⟨hθ.1.le, hθ.2.le⟩)
    (isIrreducible_restartMat proc hδ hθ)
    (restartStat_isStationary proc hδ hθ)
    (restartStat_isProbDist proc hδ hθ) r,
    treeWeightSum_restartMat_eq proc δ θ r]
  have hsum : ∑ s : ReachState proc, Matrix.treeWeightSum (restartMat proc δ θ) s =
      totalTreePoly proc δ θ := by
    rw [totalTreePoly_eq_sum]
    exact Finset.sum_congr rfl fun s _ ↦ treeWeightSum_restartMat_eq proc δ θ s
  rw [hsum]; rfl

private lemma restartMeanEstDeriv_sq_le {S : ℕ} (proc : EstimationProcedure S)
    {δ θ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    restartMeanEstDeriv proc δ θ ^ 2 ≤
      restartRisk proc hδ (θ := θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ *
        (logTotalTreeSecondDeriv proc δ θ + 16 * (S : ℝ)) ∧
      0 ≤ logTotalTreeSecondDeriv proc δ θ + 16 * (S : ℝ) := by
  classical
  have hθo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hZp := totalTreePoly_pos proc hδ hθo
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have h1θ0 : 0 < 1 - θ := by linarith [hθ.2]
  set M := Fintype.card (ReachState proc)
  set m := M - 1
  have hm_le_S : (m : ℝ) ≤ (S : ℝ) :=
    Nat.cast_le.mpr (le_trans (Nat.sub_le _ _) (card_reachState_le proc))
  let q : ℕ → ℝ := fun k ↦
    treeBernsteinB proc δ k * bernsteinBasis m k θ / totalTreePoly proc δ θ
  let s : ℕ → ℝ := fun k ↦ ((k : ℝ) - (m : ℝ) * θ) / (θ * (1 - θ))
  let p : ReachState proc × ℕ → ℝ := fun rk ↦
    treeBernsteinA proc δ rk.1 rk.2 * bernsteinBasis m rk.2 θ / totalTreePoly proc δ θ
  let α : ReachState proc × ℕ → ℝ := fun rk ↦ s rk.2 - logTotalTreeDeriv proc δ θ
  let β : ReachState proc × ℕ → ℝ := fun rk ↦ proc.est rk.1.1 - θ
  let U : Finset (ReachState proc × ℕ) := Finset.univ ×ˢ Finset.range M
  have hq_nn : ∀ k : ℕ, 0 ≤ q k := fun k ↦
    div_nonneg (mul_nonneg (Finset.sum_nonneg fun r _ ↦ treeBernsteinA_nonneg proc hδ r k)
      (mul_nonneg (pow_nonneg hθ0.le k) (pow_nonneg h1θ0.le _))) hZp.le
  have hq_sum : ∑ k ∈ Finset.range M, q k = 1 := by
    simp only [q, ← Finset.sum_div]; exact div_self hZp.ne'
  have hp_nn : ∀ rk ∈ U, 0 ≤ p rk := fun rk _ ↦
    div_nonneg (mul_nonneg (treeBernsteinA_nonneg proc hδ rk.1 rk.2)
      (mul_nonneg (pow_nonneg hθ0.le rk.2) (pow_nonneg h1θ0.le _))) hZp.le
  have hp_sum_k : ∀ k : ℕ, ∑ r : ReachState proc, p (r, k) = q k := fun k ↦ by
    dsimp [p, q, treeBernsteinB]; rw [← Finset.sum_div]; congr 1; exact (Finset.sum_mul ..).symm
  have hp_sum : ∑ rk ∈ U, p rk = 1 := by
    simp only [U, Finset.sum_product]; rw [Finset.sum_comm]; simp_rw [hp_sum_k]; exact hq_sum
  have hp_marg : ∀ r : ReachState proc,
      ∑ k ∈ Finset.range M, p (r, k) = restartStat proc hδ hθo r := by
    intro r; simp only [p, ← Finset.sum_div]
    rw [Matrix.stationary_eq_treeWeightSum_div
      (isStochasticMatrix_restartMat proc hδ ⟨hθo.1.le, hθo.2.le⟩)
      (isIrreducible_restartMat proc hδ hθo)
      (restartStat_isStationary proc hδ hθo)
      (restartStat_isProbDist proc hδ hθo) r]
    simp_rw [treeWeightSum_restartMat_eq, totalTreePoly_eq_sum]; rfl
  have hq_score : ∑ k ∈ Finset.range M, q k * s k = logTotalTreeDeriv proc δ θ := by
    dsimp [q, s, logTotalTreeDeriv, totalTreePolyDeriv, bernsteinBasisDeriv]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc]; rfl
  have hp_score : ∑ rk ∈ U, p rk * s rk.2 = logTotalTreeDeriv proc δ θ := by
    simp only [U, Finset.sum_product]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hp_sum_k]
    exact hq_score
  have hp_α_zero : ∑ rk ∈ U, p rk * α rk = 0 := by
    simp only [α, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_score, hp_sum, one_mul,
      sub_self]
  have hg'_eq : restartMeanEstDeriv proc δ θ =
      ∑ rk ∈ U, (Real.sqrt (p rk) * β rk) * (Real.sqrt (p rk) * α rk) := by
    rw [Finset.sum_congr rfl fun rk hrk ↦ by
      calc (Real.sqrt (p rk) * β rk) * (Real.sqrt (p rk) * α rk)
          = (Real.sqrt (p rk) * Real.sqrt (p rk)) * α rk * β rk := by ring
        _ = p rk * α rk * β rk := by rw [Real.mul_self_sqrt (hp_nn rk hrk)]]
    have hsub_θ : ∑ rk ∈ U, p rk * α rk * β rk = ∑ rk ∈ U, p rk * α rk * proc.est rk.1.1 := by
      simp only [β, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_α_zero, zero_mul,
        sub_zero]
    rw [hsub_θ]; simp only [U, p, α, s, Finset.sum_product]
    dsimp [restartMeanEstDeriv]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_mul]
    refine congrArg (· * proc.est r.1) ?_
    simp only [mul_sub, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
    dsimp [treePolyDeriv, treePoly, logTotalTreeDeriv, bernsteinBasisDeriv, M, m]
    rw [← Finset.sum_mul]
    field_simp [hZp.ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq U
    (fun rk ↦ Real.sqrt (p rk) * β rk) (fun rk ↦ Real.sqrt (p rk) * α rk)
  rw [← hg'_eq] at hcs
  have hfirst : ∑ rk ∈ U, (Real.sqrt (p rk) * β rk) ^ 2 = restartRisk proc hδ hθo := by
    rw [Finset.sum_congr rfl fun rk hrk ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn rk hrk)]]
    simp only [U, Finset.sum_product, β]; rw [restartRisk_def]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_mul, hp_marg r]
  have hsecond : ∑ rk ∈ U, (Real.sqrt (p rk) * α rk) ^ 2 ≤
      logTotalTreeSecondDeriv proc δ θ + 16 * (S : ℝ) := by
    rw [Finset.sum_congr rfl fun rk hrk ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn rk hrk)]]
    have hvar : ∑ rk ∈ U, p rk * α rk ^ 2 =
        (∑ k ∈ Finset.range M, q k * s k ^ 2) - logTotalTreeDeriv proc δ θ ^ 2 := by
      have hexp : ∀ rk : ReachState proc × ℕ, p rk * α rk ^ 2 =
          p rk * s rk.2 ^ 2 - 2 * logTotalTreeDeriv proc δ θ * (p rk * s rk.2) +
          logTotalTreeDeriv proc δ θ ^ 2 * p rk := fun rk ↦ by dsimp [α]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs_sq : ∑ rk ∈ U, p rk * s rk.2 ^ 2 = ∑ k ∈ Finset.range M, q k * s k ^ 2 := by
        simp only [U, Finset.sum_product]; rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hp_sum_k]
      rw [hs_sq, hp_score, hp_sum]; ring
    have hφ'_eq : logTotalTreeSecondDeriv proc δ θ =
        (∑ k ∈ Finset.range M, q k * s k ^ 2) - logTotalTreeDeriv proc δ θ ^ 2 -
        ∑ k ∈ Finset.range M,
          q k * ((k : ℝ) / θ ^ 2 + ((m : ℝ) - (k : ℝ)) / (1 - θ) ^ 2) := by
      have hlog2 : logTotalTreeSecondDeriv proc δ θ =
          totalTreePolySecondDeriv proc δ θ / totalTreePoly proc δ θ -
            logTotalTreeDeriv proc δ θ ^ 2 := by
        dsimp [logTotalTreeSecondDeriv, logTotalTreeDeriv]; field_simp [hZp.ne']
      have hnum_split : totalTreePolySecondDeriv proc δ θ =
          (∑ k ∈ Finset.range M, treeBernsteinB proc δ k * bernsteinBasis m k θ * s k ^ 2) -
          ∑ k ∈ Finset.range M, treeBernsteinB proc δ k * bernsteinBasis m k θ *
            ((k : ℝ) / θ ^ 2 + ((m : ℝ) - (k : ℝ)) / (1 - θ) ^ 2) := by
        dsimp [totalTreePolySecondDeriv, s, M, m]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hlog2, hnum_split, sub_div, sub_right_comm]
      dsimp [q]; simp_rw [div_mul_eq_mul_div, Finset.sum_div]
    have hfisher_extra : ∑ k ∈ Finset.range M,
        q k * ((k : ℝ) / θ ^ 2 + ((m : ℝ) - (k : ℝ)) / (1 - θ) ^ 2) ≤ 16 * (S : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.range M, q k * (16 * (S : ℝ)) := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hq_nn k)
            have hk_le : (k : ℝ) ≤ (m : ℝ) :=
              Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have hθ16 : 1 ≤ 16 * θ ^ 2 := by nlinarith [hθ.1]
            have h1θ16 : 1 ≤ 16 * (1 - θ) ^ 2 := by nlinarith [hθ.2]
            have h1 : (k : ℝ) / θ ^ 2 ≤ 16 * (k : ℝ) := by
              rw [div_le_iff₀ (sq_pos_of_pos hθ0)]; nlinarith
            have h2 : ((m : ℝ) - (k : ℝ)) / (1 - θ) ^ 2 ≤ 16 * ((m : ℝ) - (k : ℝ)) := by
              rw [div_le_iff₀ (sq_pos_of_pos h1θ0)]; nlinarith
            linarith
        _ = (16 * (S : ℝ)) * ∑ k ∈ Finset.range M, q k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 16 * (S : ℝ) := by rw [hq_sum, mul_one]
    linarith
  have hsecond_nn : 0 ≤ ∑ rk ∈ U, (Real.sqrt (p rk) * α rk) ^ 2 :=
    Finset.sum_nonneg fun rk _ ↦ sq_nonneg _
  rw [hfirst] at hcs
  exact ⟨hcs.trans (mul_le_mul_of_nonneg_left hsecond
    (Finset.sum_nonneg fun r _ ↦ mul_nonneg ((restartStat_isProbDist proc hδ hθo).1 r)
      (sq_nonneg _))), hsecond_nn.trans hsecond⟩

private lemma continuousOn_logTotalTreeSecondDeriv {S : ℕ} (proc : EstimationProcedure S)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ContinuousOn (logTotalTreeSecondDeriv proc δ) (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
  have hden_ne : ∀ θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), θ * (1 - θ) ≠ 0 := fun θ hθ ↦ by
    nlinarith [hθ.1, hθ.2]
  have hθ_ne : ∀ θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), θ ^ 2 ≠ 0 := fun θ hθ ↦
    pow_ne_zero 2 (by linarith [hθ.1])
  have h1θ_ne : ∀ θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), (1 - θ) ^ 2 ≠ 0 := fun θ hθ ↦
    pow_ne_zero 2 (by linarith [hθ.2])
  have hZ_cont : ContinuousOn (totalTreePoly proc δ) (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    refine continuousOn_finsetSum _ fun k _ ↦ ContinuousOn.mul continuousOn_const ?_
    change ContinuousOn (fun θ ↦ bernsteinBasis _ k θ) _
    dsimp [bernsteinBasis]; fun_prop
  have hZ'_cont : ContinuousOn (totalTreePolyDeriv proc δ) (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    refine continuousOn_finsetSum _ fun k _ ↦ ContinuousOn.mul continuousOn_const ?_
    change ContinuousOn (fun θ ↦ bernsteinBasisDeriv _ k θ) _
    dsimp [bernsteinBasisDeriv, bernsteinBasis]
    exact ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) hden_ne)
  have hZ''_cont : ContinuousOn (totalTreePolySecondDeriv proc δ)
      (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    refine continuousOn_finsetSum _ fun k _ ↦ ContinuousOn.mul continuousOn_const ?_
    change ContinuousOn (fun θ ↦ bernsteinBasis _ k θ * _) _
    dsimp [bernsteinBasis]
    exact ContinuousOn.mul (by fun_prop) (ContinuousOn.sub
      ((ContinuousOn.div (by fun_prop) (by fun_prop) hden_ne).pow 2)
      (ContinuousOn.add (ContinuousOn.div (by fun_prop) (by fun_prop) hθ_ne)
        (ContinuousOn.div (by fun_prop) (by fun_prop) h1θ_ne)))
  refine ContinuousOn.div ((hZ''_cont.mul hZ_cont).sub (hZ'_cont.mul hZ'_cont))
    (hZ_cont.pow 2) fun θ hθ ↦ ?_
  have hZp := totalTreePoly_pos proc hδ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  exact pow_ne_zero 2 hZp.ne'

private lemma fisher_bound_on_Icc {S : ℕ} [NeZero S] (proc : EstimationProcedure S) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {ε : ℝ} (hε : 0 < ε)
    (hR : ∀ θ : ℝ, (hθ : θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) →
      restartRisk proc hδ (θ := θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ≤ ε) :
    1 / (95 * (S : ℝ)) ≤ ε := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (NeZero.pos S)
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast NeZero.pos S
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_logTotalTreeSecondDeriv proc hδ))
    1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * η))
  have hN_pos : 1 ≤ N := by
    by_contra h0; push Not at h0; interval_cases N
    simp only [Nat.cast_zero] at hN; linarith [show (0 : ℝ) < 1 / (2 * η) by positivity]
  have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set h : ℝ := 1 / (2 * (N : ℝ))
  have hh_pos : 0 < h := by positivity
  have hh_lt_η : h < η := by
    dsimp [h]; rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity)).mp hN; linarith
  let t : ℕ → ℝ := fun j ↦ 1 / 4 + (j : ℝ) * h
  have ht0 : t 0 = 1 / 4 := by simp [t]
  have htN : t N = 3 / 4 := by dsimp [t, h]; field_simp [hN_pos_r.ne']; ring
  have ht_mem : ∀ j : ℕ, j ≤ N → t j ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := fun j hj ↦ by
    have hj_le : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
    refine ⟨by dsimp [t]; nlinarith [Nat.cast_nonneg (α := ℝ) j], ?_⟩
    rw [← htN]; dsimp [t]; nlinarith
  have ht_step : ∀ j : ℕ, t (j + 1) - t j = h := fun j ↦ by dsimp [t]; push_cast; ring
  have hg_diff_sq :
      (restartMeanEst proc δ (3 / 4) - restartMeanEst proc δ (1 / 4)) ^ 2 ≤
        (17 / 3 : ℝ) * (S : ℝ) * ε := by
    have htel_g : restartMeanEst proc δ (3 / 4) - restartMeanEst proc δ (1 / 4) =
        ∑ j ∈ Finset.range N,
          (restartMeanEst proc δ (t (j + 1)) - restartMeanEst proc δ (t j)) := by
      rw [Finset.sum_range_sub (fun j ↦ restartMeanEst proc δ (t j)) N, htN, ht0]
    have hcs_N := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ restartMeanEst proc δ (t (j + 1)) - restartMeanEst proc δ (t j))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hcs_N
    rw [← htel_g] at hcs_N
    have hstep_sq : ∀ j ∈ Finset.range N,
        (restartMeanEst proc δ (t (j + 1)) - restartMeanEst proc δ (t j)) ^ 2 ≤
          h * ε * (logTotalTreeDeriv proc δ (t (j + 1)) - logTotalTreeDeriv proc δ (t j) +
            h * (16 * (S : ℝ) + 1)) := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have htj_lt : t j < t (j + 1) := by linarith [ht_step j]
      have hsub_Icc : Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
        Set.Icc_subset_Icc (ht_mem j hjN.le).1 (ht_mem (j + 1) (Nat.succ_le_of_lt hjN)).2
      have hsub_oo : ∀ x ∈ Set.Icc (t j) (t (j + 1)), x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
        ⟨by linarith [(hsub_Icc hx).1], by linarith [(hsub_Icc hx).2]⟩
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (restartMeanEst proc δ)
        (restartMeanEstDeriv proc δ) htj_lt
        (fun x hx ↦
          (hasDerivAt_restartMeanEst proc hδ (hsub_oo x hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦
          hasDerivAt_restartMeanEst proc hδ (hsub_oo x (Set.Ioo_subset_Icc_self hx)))
      obtain ⟨ζ, hζ_mem, hζ_eq⟩ := exists_hasDerivAt_eq_slope (logTotalTreeDeriv proc δ)
        (logTotalTreeSecondDeriv proc δ) htj_lt
        (fun x hx ↦
          (hasDerivAt_logTotalTreeDeriv proc hδ (hsub_oo x hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦
          hasDerivAt_logTotalTreeDeriv proc hδ (hsub_oo x (Set.Ioo_subset_Icc_self hx)))
      have hξ_Icc := hsub_Icc (Set.Ioo_subset_Icc_self hξ_mem)
      have hζ_Icc := hsub_Icc (Set.Ioo_subset_Icc_self hζ_mem)
      have hdist_ξζ : dist ξ ζ < η := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hξ_mem.1, hξ_mem.2, hζ_mem.1, hζ_mem.2, ht_step j]
      have hφ'_close :
          |logTotalTreeSecondDeriv proc δ ξ - logTotalTreeSecondDeriv proc δ ζ| < 1 := by
        simpa [Real.dist_eq] using hη_uc ξ hξ_Icc ζ hζ_Icc hdist_ξζ
      have hslope_eq : ∀ {f1 f0 f' : ℝ}, (f1 - f0) / (t (j + 1) - t j) = f' →
          f1 - f0 = h * f' := fun hq ↦ by
        have h1 := (div_eq_iff (sub_ne_zero.mpr htj_lt.ne')).mp hq
        rw [ht_step j, mul_comm] at h1; exact h1
      obtain ⟨hsq_ξ, hsec_nn⟩ := restartMeanEstDeriv_sq_le proc hδ hξ_Icc
      have hpt : restartMeanEstDeriv proc δ ξ ^ 2 ≤
          ε * (logTotalTreeSecondDeriv proc δ ξ + 16 * (S : ℝ)) :=
        hsq_ξ.trans (mul_le_mul_of_nonneg_right (hR ξ hξ_Icc) hsec_nn)
      have hφ'_le : logTotalTreeSecondDeriv proc δ ξ ≤ logTotalTreeSecondDeriv proc δ ζ + 1 := by
        linarith [(abs_lt.mp hφ'_close).2]
      calc (restartMeanEst proc δ (t (j + 1)) - restartMeanEst proc δ (t j)) ^ 2
          = h ^ 2 * restartMeanEstDeriv proc δ ξ ^ 2 := by rw [hslope_eq hξ_eq.symm]; ring
        _ ≤ h ^ 2 * (ε * (logTotalTreeSecondDeriv proc δ ξ + 16 * (S : ℝ))) :=
            mul_le_mul_of_nonneg_left hpt (sq_nonneg h)
        _ ≤ h ^ 2 * (ε * (logTotalTreeSecondDeriv proc δ ζ + 16 * (S : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hε.le) (sq_nonneg h)
        _ = h * ε * (logTotalTreeDeriv proc δ (t (j + 1)) - logTotalTreeDeriv proc δ (t j) +
              h * (16 * (S : ℝ) + 1)) := by rw [hslope_eq hζ_eq.symm]; ring
    have hsum_step := Finset.sum_le_sum hstep_sq
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_range_sub (fun j ↦ logTotalTreeDeriv proc δ (t j)) N, htN, ht0,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_step
    have hNh : (N : ℝ) * h = 1 / 2 := by dsimp [h]; field_simp [hN_pos_r.ne']
    have hm_le : ((Fintype.card (ReachState proc) - 1 : ℕ) : ℝ) ≤ (S : ℝ) :=
      Nat.cast_le.mpr (le_trans (Nat.sub_le _ _) (card_reachState_le proc))
    have hφ_hi : logTotalTreeDeriv proc δ (3 / 4) ≤ (4 / 3 : ℝ) * (S : ℝ) := by
      have hZp := totalTreePoly_pos proc hδ (θ := 3 / 4) ⟨by norm_num, by norm_num⟩
      rw [logTotalTreeDeriv, div_le_iff₀ hZp]
      dsimp [totalTreePolyDeriv, bernsteinBasisDeriv]
      calc _ ≤ ∑ k ∈ Finset.range (Fintype.card (ReachState proc)),
              treeBernsteinB proc δ k *
                bernsteinBasis (Fintype.card (ReachState proc) - 1) k (3 / 4) *
                ((4 / 3 : ℝ) * (S : ℝ)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hB_nn : 0 ≤ treeBernsteinB proc δ k :=
              Finset.sum_nonneg fun r _ ↦ treeBernsteinA_nonneg proc hδ r k
            have hb_nn : 0 ≤ bernsteinBasis (Fintype.card (ReachState proc) - 1) k (3 / 4) :=
              mul_nonneg (by positivity) (by norm_num)
            have hk_le : (k : ℝ) ≤ ((Fintype.card (ReachState proc) - 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))
            have hden34 : ((3 / 4 : ℝ) * (1 - 3 / 4)) = 3 / 16 := by norm_num
            have hsc : (((k : ℝ) - ((Fintype.card (ReachState proc) - 1 : ℕ) : ℝ) * (3 / 4)) /
                ((3 / 4) * (1 - 3 / 4))) ≤ (4 / 3 : ℝ) * (S : ℝ) := by
              rw [hden34, div_le_iff₀ (by norm_num)]; linarith
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hsc (mul_nonneg hB_nn hb_nn)
        _ = (4 / 3 : ℝ) * (S : ℝ) * totalTreePoly proc δ (3 / 4) := by
            dsimp [totalTreePoly]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hφ_lo : -((4 / 3 : ℝ) * (S : ℝ)) ≤ logTotalTreeDeriv proc δ (1 / 4) := by
      have hZp := totalTreePoly_pos proc hδ (θ := 1 / 4) ⟨by norm_num, by norm_num⟩
      rw [logTotalTreeDeriv, le_div_iff₀ hZp]
      dsimp [totalTreePolyDeriv, bernsteinBasisDeriv]
      calc -((4 / 3 : ℝ) * (S : ℝ)) * totalTreePoly proc δ (1 / 4)
          = ∑ k ∈ Finset.range (Fintype.card (ReachState proc)),
              treeBernsteinB proc δ k *
                bernsteinBasis (Fintype.card (ReachState proc) - 1) k (1 / 4) *
                (-((4 / 3 : ℝ) * (S : ℝ))) := by
            dsimp [totalTreePoly]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ _ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hB_nn : 0 ≤ treeBernsteinB proc δ k :=
              Finset.sum_nonneg fun r _ ↦ treeBernsteinA_nonneg proc hδ r k
            have hb_nn : 0 ≤ bernsteinBasis (Fintype.card (ReachState proc) - 1) k (1 / 4) :=
              mul_nonneg (by positivity) (by norm_num)
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have hden14 : ((1 / 4 : ℝ) * (1 - 1 / 4)) = 3 / 16 := by norm_num
            have hsc : -((4 / 3 : ℝ) * (S : ℝ)) ≤
                (((k : ℝ) - ((Fintype.card (ReachState proc) - 1 : ℕ) : ℝ) * (1 / 4)) /
                  ((1 / 4) * (1 - 1 / 4))) := by
              rw [hden14, le_div_iff₀ (by norm_num)]; linarith
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hsc (mul_nonneg hB_nn hb_nn)
    calc _ ≤ (N : ℝ) * (h * ε * (logTotalTreeDeriv proc δ (3 / 4) -
            logTotalTreeDeriv proc δ (1 / 4) + (N : ℝ) * (h * (16 * (S : ℝ) + 1)))) :=
          hcs_N.trans (mul_le_mul_of_nonneg_left hsum_step (Nat.cast_nonneg N))
      _ = ((N : ℝ) * h) * ε * (logTotalTreeDeriv proc δ (3 / 4) -
            logTotalTreeDeriv proc δ (1 / 4) + ((N : ℝ) * h) * (16 * (S : ℝ) + 1)) := by ring
      _ = (1 / 2 : ℝ) * ε * (logTotalTreeDeriv proc δ (3 / 4) -
            logTotalTreeDeriv proc δ (1 / 4) + (1 / 2 : ℝ) * (16 * (S : ℝ) + 1)) := by rw [hNh]
      _ ≤ (17 / 3 : ℝ) * (S : ℝ) * ε := by
          have : logTotalTreeDeriv proc δ (3 / 4) - logTotalTreeDeriv proc δ (1 / 4) +
              (1 / 2 : ℝ) * (16 * (S : ℝ) + 1) ≤ (34 / 3 : ℝ) * (S : ℝ) := by linarith
          nlinarith
  have hbias_sq : ∀ {θ : ℝ} (hθ : θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)),
      (restartMeanEst proc δ θ - θ) ^ 2 ≤ ε := by
    intro θ hθ
    have hθo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hprob := restartStat_isProbDist proc hδ hθo
    have hg_sub : restartMeanEst proc δ θ - θ =
        ∑ r : ReachState proc, (Real.sqrt (restartStat proc hδ hθo r)) *
          (Real.sqrt (restartStat proc hδ hθo r) * (proc.est r.1 - θ)) := by
      rw [restartMeanEst_eq_sum proc hδ hθo]
      have h1 : θ = ∑ r : ReachState proc, restartStat proc hδ hθo r * θ := by
        rw [← Finset.sum_mul, hprob.2, one_mul]
      calc _ = ∑ r : ReachState proc, restartStat proc hδ hθo r * proc.est r.1 -
              ∑ r : ReachState proc, restartStat proc hδ hθo r * θ := congrArg (_ - ·) h1
        _ = ∑ r : ReachState proc,
              (restartStat proc hδ hθo r * proc.est r.1 - restartStat proc hδ hθo r * θ) :=
            (Finset.sum_sub_distrib ..).symm
        _ = _ := Finset.sum_congr rfl fun r _ ↦ by
            rw [← mul_sub]; conv_lhs => rw [← Real.mul_self_sqrt (hprob.1 r)]
            ring
    have hcs_b := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ReachState proc))
      (fun r ↦ Real.sqrt (restartStat proc hδ hθo r))
      (fun r ↦ Real.sqrt (restartStat proc hδ hθo r) * (proc.est r.1 - θ))
    rw [← hg_sub] at hcs_b
    have hs1 : ∑ r : ReachState proc, Real.sqrt (restartStat proc hδ hθo r) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hprob.1 _)]; exact hprob.2
    have hs2 : ∑ r : ReachState proc,
        (Real.sqrt (restartStat proc hδ hθo r) * (proc.est r.1 - θ)) ^ 2 =
        restartRisk proc hδ hθo := by
      rw [restartRisk_def]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, Real.sq_sqrt (hprob.1 r)]
    rw [hs1, hs2, one_mul] at hcs_b
    exact hcs_b.trans (hR θ hθ)
  by_contra! hlt
  have hε_lt_81 : ε < (1 / 9 : ℝ) ^ 2 := by
    have h95 : 1 / (95 * (S : ℝ)) ≤ 1 / 95 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsqrt_lt : Real.sqrt ε < 1 / 9 := (Real.sqrt_lt' (by norm_num)).mpr hε_lt_81
  have hb1 := Real.abs_le_sqrt (hbias_sq (θ := 1 / 4) ⟨by norm_num, by norm_num⟩)
  have hb3 := Real.abs_le_sqrt (hbias_sq (θ := 3 / 4) ⟨by norm_num, by norm_num⟩)
  have hdiff_ge : 5 / 18 < restartMeanEst proc δ (3 / 4) - restartMeanEst proc δ (1 / 4) := by
    linarith [(abs_le.mp hb1).2, (abs_le.mp hb3).1, hsqrt_lt]
  have hdiff_sq_gt : 25 / 324 <
      (restartMeanEst proc δ (3 / 4) - restartMeanEst proc δ (1 / 4)) ^ 2 := by nlinarith
  have hrhs_lt : (17 / 3 : ℝ) * (S : ℝ) * ε < 17 / 285 := by
    have hmul := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < (17 / 3 : ℝ) * (S : ℝ) by positivity)
    have hcancel : (17 / 3 : ℝ) * (S : ℝ) * (1 / (95 * (S : ℝ))) = 17 / 285 := by
      field_simp [hS_pos.ne']; norm_num
    linarith
  linarith [hg_diff_sq]

/-! ### 4. Bivariate Bernstein Cancellation and Uniform $\delta \to 0^+$ Passage -/

private noncomputable def deltaBernsteinA {S : ℕ} (proc : EstimationProcedure S) (θ : ℝ)
    (r : ReachState proc) (j : ℕ) : ℝ := by
  classical
  let E := (Finset.univ : Finset (ReachState proc)).erase r
  exact ∑ f : {f : ReachState proc → ReachState proc // Matrix.IsInArborescence r f},
    ∑ T ∈ E.powerset.filter (fun T ↦ T.card = j),
      (∏ x ∈ T, (if f.1 x = sInitReach proc then (1 : ℝ) else 0)) *
        (∏ x ∈ E \ T, restrictMat proc θ x (f.1 x))

private noncomputable def deltaBernsteinB {S : ℕ} (proc : EstimationProcedure S) (θ : ℝ)
    (j : ℕ) : ℝ :=
  ∑ r : ReachState proc, deltaBernsteinA proc θ r j

private lemma deltaBernsteinA_nonneg {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (r : ReachState proc) (j : ℕ) :
    0 ≤ deltaBernsteinA proc θ r j := by
  classical
  have hPR := isStochasticMatrix_restrictMat proc hθ
  dsimp [deltaBernsteinA]
  exact Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun T _ ↦
    mul_nonneg (Finset.prod_nonneg fun x _ ↦ by split_ifs <;> norm_num)
      (Finset.prod_nonneg fun x _ ↦ hPR.1 x (f.1 x))

private lemma deltaBernsteinB_nonneg {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    0 ≤ deltaBernsteinB proc θ j :=
  Finset.sum_nonneg fun r _ ↦ deltaBernsteinA_nonneg proc hθ r j

private lemma continuous_deltaBernsteinA {S : ℕ} (proc : EstimationProcedure S)
    (r : ReachState proc) (j : ℕ) :
    Continuous (fun θ : ℝ ↦ deltaBernsteinA proc θ r j) := by
  classical
  dsimp [deltaBernsteinA]
  refine continuous_finsetSum _ fun f _ ↦ continuous_finsetSum _ fun T _ ↦ ?_
  refine Continuous.mul continuous_const (continuous_finsetProd _ fun x _ ↦ ?_)
  simp only [restrictMat_def, transitionMatrix_apply]
  by_cases h0 : proc.update x.1 false = (f.1 x).1 <;>
    by_cases h1 : proc.update x.1 true = (f.1 x).1 <;>
    simp only [h0, h1, ↓reduceIte, add_zero, zero_add] <;> fun_prop

private lemma continuous_deltaBernsteinB {S : ℕ} (proc : EstimationProcedure S) (j : ℕ) :
    Continuous (fun θ : ℝ ↦ deltaBernsteinB proc θ j) :=
  continuous_finsetSum _ fun r _ ↦ continuous_deltaBernsteinA proc r j

private lemma mul_pos_iff_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b :=
  ⟨fun h ↦ ⟨pos_of_mul_pos_left h hb, pos_of_mul_pos_right h ha⟩, fun h ↦ mul_pos h.1 h.2⟩

private lemma finset_prod_pos_iff_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ x ∈ s, 0 ≤ a x) :
    0 < ∏ x ∈ s, a x ↔ ∀ x ∈ s, 0 < a x :=
  ⟨fun hp x hx ↦ lt_of_le_of_ne (ha x hx) fun h0 ↦
    hp.ne' (Finset.prod_eq_zero hx h0.symm), Finset.prod_pos⟩

private lemma deltaBernsteinA_pos_iff_half {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (r : ReachState proc) (j : ℕ) :
    0 < deltaBernsteinA proc θ r j ↔ 0 < deltaBernsteinA proc (1 / 2) r j := by
  classical
  have hPRθ := isStochasticMatrix_restrictMat proc ⟨hθ.1.le, hθ.2.le⟩
  have hPRh := isStochasticMatrix_restrictMat proc (θ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hnn_ind : ∀ (f : ReachState proc → ReachState proc) (T : Finset (ReachState proc)),
      0 ≤ ∏ x ∈ T, (if f x = sInitReach proc then (1 : ℝ) else 0) :=
    fun f T ↦ Finset.prod_nonneg fun x _ ↦ by split_ifs <;> norm_num
  dsimp [deltaBernsteinA]
  rw [Finset.sum_pos_iff_of_nonneg fun f _ ↦ Finset.sum_nonneg fun T _ ↦
        mul_nonneg (hnn_ind f.1 T) (Finset.prod_nonneg fun x _ ↦ hPRθ.1 x (f.1 x)),
      Finset.sum_pos_iff_of_nonneg fun f _ ↦ Finset.sum_nonneg fun T _ ↦
        mul_nonneg (hnn_ind f.1 T) (Finset.prod_nonneg fun x _ ↦ hPRh.1 x (f.1 x))]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [Finset.sum_pos_iff_of_nonneg fun T _ ↦
        mul_nonneg (hnn_ind f.1 T) (Finset.prod_nonneg fun x _ ↦ hPRθ.1 x (f.1 x)),
      Finset.sum_pos_iff_of_nonneg fun T _ ↦
        mul_nonneg (hnn_ind f.1 T) (Finset.prod_nonneg fun x _ ↦ hPRh.1 x (f.1 x))]
  refine exists_congr fun T ↦ and_congr_right fun _ ↦ ?_
  rw [mul_pos_iff_nonneg (hnn_ind f.1 T) (Finset.prod_nonneg fun x _ ↦ hPRθ.1 x (f.1 x)),
    mul_pos_iff_nonneg (hnn_ind f.1 T) (Finset.prod_nonneg fun x _ ↦ hPRh.1 x (f.1 x))]
  refine and_congr_right fun _ ↦ ?_
  rw [finset_prod_pos_iff_of_nonneg _ fun x _ ↦ hPRθ.1 x (f.1 x),
    finset_prod_pos_iff_of_nonneg _ fun x _ ↦ hPRh.1 x (f.1 x)]
  exact forall₂_congr fun x _ ↦ transitionMatrix_pos_iff_half proc.update hθ x.1 (f.1 x).1

private lemma deltaBernsteinB_pos_iff_half {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    0 < deltaBernsteinB proc θ j ↔ 0 < deltaBernsteinB proc (1 / 2) j := by
  dsimp [deltaBernsteinB]
  rw [Finset.sum_pos_iff_of_nonneg
        fun r _ ↦ deltaBernsteinA_nonneg proc ⟨hθ.1.le, hθ.2.le⟩ r j,
      Finset.sum_pos_iff_of_nonneg
        fun r _ ↦ deltaBernsteinA_nonneg proc (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ r j]
  exact exists_congr fun r ↦ and_congr_right fun _ ↦ deltaBernsteinA_pos_iff_half proc hθ r j

private lemma treeWeightSum_restartMat_eq_delta {S : ℕ} (proc : EstimationProcedure S) (δ θ : ℝ)
    (r : ReachState proc) :
    Matrix.treeWeightSum (restartMat proc δ θ) r =
      ∑ j ∈ Finset.range (Fintype.card (ReachState proc)),
        deltaBernsteinA proc θ r j *
          bernsteinBasis (Fintype.card (ReachState proc) - 1) j δ := by
  classical
  set m := Fintype.card (ReachState proc) - 1
  have hm_succ : m + 1 = Fintype.card (ReachState proc) :=
    Nat.sub_add_cancel (card_reachState_pos proc)
  let E := (Finset.univ : Finset (ReachState proc)).erase r
  have hE_card : E.card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  rw [Matrix.treeWeightSum_def, ← hm_succ]
  simp_rw [Matrix.arborescenceWeight_def, deltaBernsteinA, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hrew : ∏ x ∈ E, restartMat proc δ θ x (f.1 x) =
      ∏ x ∈ E, (δ * (if f.1 x = sInitReach proc then (1 : ℝ) else 0) +
        (1 - δ) * restrictMat proc θ x (f.1 x)) :=
    Finset.prod_congr rfl fun x _ ↦ by simp only [restartMat_def]; split_ifs <;> ring
  rw [hrew, prod_affine_eq_bernstein, hE_card]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]

private noncomputable def restartNumR {S : ℕ} (proc : EstimationProcedure S) (m d : ℕ)
    (r : ReachState proc) (δ θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc d m, deltaBernsteinA proc θ r j * (δ ^ (j - d) * (1 - δ) ^ (m - j))

private noncomputable def restartDenR {S : ℕ} (proc : EstimationProcedure S) (m d : ℕ)
    (δ θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc d m, deltaBernsteinB proc θ j * (δ ^ (j - d) * (1 - δ) ^ (m - j))

private noncomputable def restartRiskExt {S : ℕ} (proc : EstimationProcedure S) (m d : ℕ)
    (p : ℝ × ℝ) : ℝ :=
  ∑ r : ReachState proc, (restartNumR proc m d r p.1 p.2 / restartDenR proc m d p.1 p.2) *
    (proc.est r.1 - p.2) ^ 2

private lemma exists_uniform_restartRisk_le {S : ℕ} (proc : EstimationProcedure S) {B : ℝ}
    (hB : ∀ θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), asymptoticRisk proc θ < B) :
    ∃ δ : ℝ, ∃ hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ θ : ℝ, (hθ : θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) →
        restartRisk proc hδ (θ := θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ≤ B := by
  classical
  set M := Fintype.card (ReachState proc)
  set m := M - 1
  have hm_succ : m + 1 = M := Nat.sub_add_cancel (card_reachState_pos proc)
  have hex_j : ∃ j : ℕ, j < M ∧ 0 < deltaBernsteinB proc (1 / 2) j := by
    have hZ_pos : 0 < ∑ r : ReachState proc,
        Matrix.treeWeightSum (restartMat proc (1 / 4) (1 / 2)) r :=
      Finset.sum_pos (fun r _ ↦ Matrix.treeWeightSum_pos_of_isIrreducible
        (isIrreducible_restartMat proc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩) r)
        ⟨sInitReach proc, Finset.mem_univ _⟩
    simp_rw [treeWeightSum_restartMat_eq_delta] at hZ_pos; rw [Finset.sum_comm] at hZ_pos
    obtain ⟨j, hjM, hj_pos⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦
      Finset.sum_nonneg fun r _ ↦ mul_nonneg
        (deltaBernsteinA_nonneg proc (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ r j)
        (mul_nonneg (by positivity) (by positivity))).mp hZ_pos
    rw [← Finset.sum_mul] at hj_pos
    exact ⟨j, Finset.mem_range.mp hjM,
      pos_of_mul_pos_left hj_pos (mul_nonneg (by positivity) (by positivity))⟩
  let d : ℕ := Nat.find hex_j
  have hd_spec : d < M ∧ 0 < deltaBernsteinB proc (1 / 2) d := Nat.find_spec hex_j
  have hd_min : ∀ j < d, ¬(j < M ∧ 0 < deltaBernsteinB proc (1 / 2) j) :=
    fun j hj ↦ Nat.find_min hex_j hj
  have hd_le_m : d ≤ m := Nat.le_sub_one_of_lt hd_spec.1
  have hA_zero_lt_d : ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ r : ReachState proc, ∀ j < d, deltaBernsteinA proc θ r j = 0 := by
    intro θ hθ r j hjd
    have hhc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hB_zero : deltaBernsteinB proc (1 / 2) j = 0 :=
      le_antisymm (not_lt.mp fun hp ↦ hd_min j hjd ⟨lt_trans hjd hd_spec.1, hp⟩)
        (deltaBernsteinB_nonneg proc hhc j)
    have hA_half_zero : deltaBernsteinA proc (1 / 2) r j = 0 := by
      have hle : deltaBernsteinA proc (1 / 2) r j ≤ deltaBernsteinB proc (1 / 2) j :=
        Finset.single_le_sum (fun s _ ↦ deltaBernsteinA_nonneg proc hhc s j) (Finset.mem_univ r)
      have hnn := deltaBernsteinA_nonneg proc hhc r j
      rw [hB_zero] at hle
      exact le_antisymm hle hnn
    by_contra hne
    have hpos : 0 < deltaBernsteinA proc θ r j :=
      lt_of_le_of_ne (deltaBernsteinA_nonneg proc ⟨hθ.1.le, hθ.2.le⟩ r j) (Ne.symm hne)
    have hpos_half := (deltaBernsteinA_pos_iff_half proc hθ r j).mp hpos
    rw [hA_half_zero] at hpos_half
    exact lt_irrefl (0 : ℝ) hpos_half
  have hdenR_pos : ∀ {δ θ : ℝ}, δ ∈ Set.Icc (0 : ℝ) (1 / 2) → θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
      0 < restartDenR proc m d δ θ := by
    intro δ θ hδ hθ
    have hθo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h1δ : 0 < 1 - δ := by linarith [hδ.2]
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg
      (deltaBernsteinB_nonneg proc ⟨hθo.1.le, hθo.2.le⟩ j)
      (mul_nonneg (pow_nonneg hδ.1 _) (pow_nonneg h1δ.le _)))
      ⟨d, Finset.mem_Icc.mpr ⟨le_rfl, hd_le_m⟩, ?_⟩
    simp only [Nat.sub_self, pow_zero, one_mul]
    exact mul_pos ((deltaBernsteinB_pos_iff_half proc hθo d).mpr hd_spec.2) (pow_pos h1δ _)
  have hRext_cont : ContinuousOn (restartRiskExt proc m d)
      (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    refine continuousOn_finsetSum _ fun r _ ↦ ContinuousOn.mul ?_ (by fun_prop)
    refine ContinuousOn.div ?_ ?_ fun p hp ↦ (hdenR_pos hp.1 hp.2).ne'
    · refine continuousOn_finsetSum _ fun j _ ↦ ContinuousOn.mul ?_ (by fun_prop)
      exact (continuous_deltaBernsteinA proc r j).comp_continuousOn continuousOn_snd
    · refine continuousOn_finsetSum _ fun j _ ↦ ContinuousOn.mul ?_ (by fun_prop)
      exact (continuous_deltaBernsteinB proc j).comp_continuousOn continuousOn_snd
  have hRext_eq : ∀ {δ θ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
      (hθ : θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)),
      restartRiskExt proc m d (δ, θ) =
        restartRisk proc hδ (θ := θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ := by
    intro δ θ hδ hθ
    have hθo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hδd_pos : 0 < δ ^ d := pow_pos hδ.1 d
    have hrange_eq : Finset.range M = Finset.range d ∪ Finset.Icc d m := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range d) (Finset.Icc d m) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    have hnum_factor : ∀ r : ReachState proc,
        Matrix.treeWeightSum (restartMat proc δ θ) r = δ ^ d * restartNumR proc m d r δ θ := by
      intro r; rw [treeWeightSum_restartMat_eq_delta, hrange_eq, Finset.sum_union hdisj]
      have hlow : ∑ j ∈ Finset.range d,
          deltaBernsteinA proc θ r j * bernsteinBasis m j δ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hA_zero_lt_d hθo r j (Finset.mem_range.mp hj), zero_mul]
      rw [hlow, zero_add]; dsimp [restartNumR]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp [bernsteinBasis]
      have hpow : δ ^ j = δ ^ d * δ ^ (j - d) := by
        rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp hj).1]
      rw [hpow]; ring
    have hden_factor :
        (∑ r : ReachState proc, Matrix.treeWeightSum (restartMat proc δ θ) r) =
          δ ^ d * restartDenR proc m d δ θ := by
      simp_rw [hnum_factor, ← Finset.mul_sum]; congr 1
      dsimp [restartNumR, restartDenR, deltaBernsteinB]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
    dsimp [restartRiskExt]; rw [restartRisk_def proc hδ hθo]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
    rw [Matrix.stationary_eq_treeWeightSum_div
      (isStochasticMatrix_restartMat proc hδ ⟨hθo.1.le, hθo.2.le⟩)
      (isIrreducible_restartMat proc hδ hθo)
      (restartStat_isStationary proc hδ hθo)
      (restartStat_isProbDist proc hδ hθo) r, hnum_factor r, hden_factor]
    field_simp [hδd_pos.ne']
  have hRext_zero : ∀ θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      restartRiskExt proc m d (0, θ) = asymptoticRisk proc θ := by
    intro θ hθ
    have hθo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcont1 : ContinuousOn (fun δ : ℝ ↦ restartRiskExt proc m d (δ, θ))
        (Set.Icc (0 : ℝ) (1 / 2)) :=
      hRext_cont.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        fun δ hδ ↦ ⟨hδ, hθ⟩
    have hlim1 : Tendsto (fun δ : ℝ ↦ restartRiskExt proc m d (δ, θ)) (𝓝[>] (0 : ℝ))
        (𝓝 (restartRiskExt proc m d (0, θ))) :=
      (hcont1 0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (by norm_num))
    have hlim2 : Tendsto (fun δ : ℝ ↦ restartRiskExt proc m d (δ, θ)) (𝓝[>] (0 : ℝ))
        (𝓝 (asymptoticRisk proc θ)) := by
      refine (tendsto_restartRisk_nhdsWithin_zero proc hθo).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with δ hδ
      simp only [hδ, ↓reduceDIte]
      exact (hRext_eq hδ hθ).symm
    exact tendsto_nhds_unique hlim1 hlim2
  have hcont_zero : ContinuousOn (fun θ : ℝ ↦ restartRiskExt proc m d (0, θ))
      (Set.Icc (1 / 4 : ℝ) (3 / 4)) :=
    hRext_cont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      fun θ hθ ↦ ⟨⟨le_rfl, by norm_num⟩, hθ⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(1 / 4 : ℝ), ⟨by norm_num, by norm_num⟩⟩ hcont_zero
  set M₀ := restartRiskExt proc m d (0, θ₀)
  have hM₀_lt : M₀ < B := by dsimp [M₀]; rw [hRext_zero θ₀ hθ₀_mem]; exact hB θ₀ hθ₀_mem
  set gap := (B - M₀) / 2
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hRext_cont) gap hgap_pos
  set δ₀ := min (1 / 4 : ℝ) (η / 2)
  have hδ₀_mem : δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) (by positivity), lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  refine ⟨δ₀, hδ₀_mem, fun θ hθ ↦ ?_⟩
  rw [← hRext_eq hδ₀_mem hθ]
  have hdist : dist (δ₀, θ) (0, θ) < η := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by simp [hη_pos]⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀_mem.1]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hclose : |restartRiskExt proc m d (δ₀, θ) - restartRiskExt proc m d (0, θ)| < gap := by
    simpa [Real.dist_eq] using hη_uc (δ₀, θ) ⟨⟨hδ₀_mem.1.le, hδ₀_mem.2.le⟩, hθ⟩
      (0, θ) ⟨⟨le_rfl, by norm_num⟩, hθ⟩ hdist
  have hle_M₀ : restartRiskExt proc m d (0, θ) ≤ M₀ := hθ₀_max hθ
  dsimp [gap] at hclose
  linarith [(abs_lt.mp hclose).2]

private lemma exists_asymptoticRisk_ge_inv_hundred {S : ℕ} [NeZero S]
    (proc : EstimationProcedure S) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, 1 / (100 * (S : ℝ)) ≤ asymptoticRisk proc θ := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (NeZero.pos S)
  by_contra! hall
  have hB : ∀ θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      asymptoticRisk proc θ < 1 / (100 * (S : ℝ)) :=
    fun θ hθ ↦ hall θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨δ, hδ, hR⟩ := exists_uniform_restartRisk_le proc hB
  have h95 := fisher_bound_on_Icc proc hδ (ε := 1 / (100 * (S : ℝ))) (by positivity) hR
  have hlt : 1 / (100 * (S : ℝ)) < 1 / (95 * (S : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact hlt.not_ge h95

/-- Every deterministic $S$-state estimation procedure ($S \ge 1$) incurs asymptotic quadratic risk
at least $\frac{1}{256 S}$ at some parameter $\theta \in [0, 1]$. -/
theorem exists_asymptoticRisk_ge_inv {S : ℕ} [NeZero S] (proc : EstimationProcedure S) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, 1 / (256 * (S : ℝ)) ≤ asymptoticRisk proc θ := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (NeZero.pos S)
  obtain ⟨θ, hθ, h100⟩ := exists_asymptoticRisk_ge_inv_hundred proc
  have h256_le : 1 / (256 * (S : ℝ)) ≤ 1 / (100 * (S : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨θ, hθ, h256_le.trans h100⟩

/-- **Leighton–Rivest minimax lower bound** (`arXiv:2206.09390v1`, Section 1, lines 114 & 135–140):
for every $S \ge 1$, the deterministic minimax asymptotic quadratic risk satisfies
$R(S) \ge \frac{1}{256 S}$. -/
theorem minimaxRisk_ge_inv (S : ℕ) [NeZero S] :
    1 / (256 * (S : ℝ)) ≤ minimaxRisk S :=
  le_minimaxRisk_of_forall exists_asymptoticRisk_ge_inv

/-- Quadratic-denominator minimax lower bound $R(S) \ge \frac{1}{64 S^2}$ for all $S \ge 1$. -/
theorem minimaxRisk_ge_inv_sq (S : ℕ) [NeZero S] :
    1 / (64 * (S : ℝ) ^ 2) ≤ minimaxRisk S := by
  rcases eq_or_ne S 1 with rfl | hS1
  · simp only [Nat.cast_one, one_pow, mul_one]
    refine le_minimaxRisk_of_forall fun proc ↦ ?_
    let s0 : Fin 1 := 0
    have hconst : ∀ (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1),
        asymptoticRisk proc θ = (proc.est s0 - θ) ^ 2 := by
      intro θ hθ
      refine asymptoticRisk_eq_of_tendsto proc θ
        (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [cesaroRiskAt_def]
      have hinner : ∀ i ∈ Finset.Icc 1 n,
          ∑ s : Fin 1, ((transitionMatrix proc.update θ ^ i) proc.s_init s) *
            (proc.est s - θ) ^ 2 = (proc.est s0 - θ) ^ 2 := by
        intro i _
        have hpow := (isStochasticMatrix_transitionMatrix proc.update hθ).pow i
        have hsum1 : ((transitionMatrix proc.update θ ^ i) proc.s_init s0) = 1 := by
          simpa [s0] using hpow.2 proc.s_init
        rw [Fin.sum_univ_one, hsum1, one_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((n + 1 - 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : n + 1 - 1 = n)
      rw [hcard]; field_simp [hnpos.ne']
    by_cases hc : proc.est s0 ≤ 1 / 2
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [hconst 1 ⟨zero_le_one, le_rfl⟩]; nlinarith [proc.est_nonneg s0]
    · push Not at hc
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hconst 0 ⟨le_rfl, zero_le_one⟩]; nlinarith [proc.est_le_one s0]
  · have hS2 : 2 ≤ S := by have := NeZero.pos S; omega
    have hS2_r : (2 : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr hS2
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (NeZero.pos S)
    have hcmp : 1 / (64 * (S : ℝ) ^ 2) ≤ 1 / (100 * (S : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact hcmp.trans (le_minimaxRisk_of_forall exists_asymptoticRisk_ge_inv_hundred)

end Papers.arxiv_2206_09390
