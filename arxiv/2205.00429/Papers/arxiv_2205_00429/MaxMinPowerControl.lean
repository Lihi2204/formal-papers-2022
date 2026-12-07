module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Renato L. G. Cavalcante,
   Slawomir Stanczak, Martin Schubert, Ronald Boehnke, Wen Xu, "Closed-form max-min power
   control for some cellular and cell-free massive MIMO networks", arXiv:2205.00429 (v2),
   https://arxiv.org/abs/2205.00429. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Optimization.MonotoneOperator.ConditionalEigenvalue
public import PaperLib.Optimization.MonotoneOperator.StandardInterference
public import Papers.arxiv_2205_00429.SpectralPreliminaries

import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Max-Min Power Control with Polyhedral Power Constraints

Formalizes Sections II-A and II-B of Miretti, Cavalcante, Stańczak, Schubert, Böhnke, and Xu
(`arXiv:2205.00429v2`, `powercontrol_vtc22.tex:138-276`):

1. **Problem (P1) and polyhedral feasible set**:
   - `Papers.arxiv_2205_00429.feasibleSet`, `Papers.arxiv_2205_00429.userUtility`,
     `Papers.arxiv_2205_00429.minUtility`, `Papers.arxiv_2205_00429.IsP1Solution`.
   - `Papers.arxiv_2205_00429.PowerConstraintAssumption` and its matrix characterization
     `powerConstraintAssumption_iff_exists_pos_entry`.
   - Topological and geometric properties: compactness, convexity,
     downward comprehensiveness, and nonempty interior of `feasibleSet`.
2. **Induced monotone norm and special cases**:
   - `Papers.arxiv_2205_00429.constraintNorm`, `isMonotoneNorm_constraintNorm`, and
     `feasibleSet_eq_nonneg_unitBall`.
   - Reduction to scaled `ℓ∞` norm (`constraintNorm_one_eq_piNorm`) and scaled `ℓ¹` norm
     (`constraintNorm_allOnes_eq_l1Norm`).
3. **Epigraph reformulation (P2)**:
   - `Papers.arxiv_2205_00429.scaledMatrix`, `Papers.arxiv_2205_00429.scaledNoise`,
     `Papers.arxiv_2205_00429.affineInterferenceMap`, `IsP2Feasible`, `IsP2Solution`.
   - `Papers.arxiv_2205_00429.isP1Solution_of_isP2Solution`: any solution `(tStar, pStar)` of
     Problem (P2) solves Problem (P1) with optimal value `tStar`.
4. **Closed-form spectral radius and linear system solution**:
   - `Papers.arxiv_2205_00429.augmentedMatrix`,
     `Papers.arxiv_2205_00429.optimalUtility`,
     `Papers.arxiv_2205_00429.optimalPower`.
   - `Papers.arxiv_2205_00429.existsUnique_isP2Solution_closedForm`: uniqueness of the solution
     to (P2), closed-form expressions for `tStar` and `pStar`, nonsingularity of
     `1 - tStar • scaledMatrix b C`, and the 1-dimensional Perron eigenvector characterization for
     every active matrix `augmentedMatrix ... n` attaining `(optimalUtility ...)⁻¹`.
   - `Papers.arxiv_2205_00429.isP1Solution_optimalPower`: direct closed-form solution to (P1).

## Main declarations

* `Papers.arxiv_2205_00429.feasibleSet`, `Papers.arxiv_2205_00429.userUtility`,
  `Papers.arxiv_2205_00429.minUtility`, `Papers.arxiv_2205_00429.IsP1Solution`,
  `Papers.arxiv_2205_00429.PowerConstraintAssumption`.
* `Papers.arxiv_2205_00429.isCompact_feasibleSet`,
  `Papers.arxiv_2205_00429.convex_feasibleSet`,
  `Papers.arxiv_2205_00429.downwardComprehensive_feasibleSet`,
  `Papers.arxiv_2205_00429.nonempty_interior_feasibleSet`.
* `Papers.arxiv_2205_00429.constraintNorm`,
  `Papers.arxiv_2205_00429.isMonotoneNorm_constraintNorm`,
  `Papers.arxiv_2205_00429.feasibleSet_eq_nonneg_unitBall`,
  `Papers.arxiv_2205_00429.constraintNorm_one_eq_piNorm`,
  `Papers.arxiv_2205_00429.constraintNorm_allOnes_eq_l1Norm`.
* `Papers.arxiv_2205_00429.scaledMatrix`, `Papers.arxiv_2205_00429.scaledNoise`,
  `Papers.arxiv_2205_00429.IsP2Feasible`, `Papers.arxiv_2205_00429.IsP2Solution`,
  `Papers.arxiv_2205_00429.isP1Solution_of_isP2Solution`.
* `Papers.arxiv_2205_00429.augmentedMatrix`, `Papers.arxiv_2205_00429.optimalUtility`,
  `Papers.arxiv_2205_00429.optimalPower`,
  `Papers.arxiv_2205_00429.existsUnique_isP2Solution_closedForm`,
  `Papers.arxiv_2205_00429.isP1Solution_optimalPower`.

## Source correspondence

Formalizes Sections II-A and II-B of `arXiv:2205.00429v2` (`powercontrol_vtc22.tex:138-276`):

* `\label{eq:P1}` (`powercontrol_vtc22.tex:141-154`): `feasibleSet`, `userUtility`, `minUtility`,
  `IsP1Solution`.
* `\label{assumption.power}` (`powercontrol_vtc22.tex:165-168`): `PowerConstraintAssumption`,
  `powerConstraintAssumption_iff_exists_pos_entry`.
* `\label{remark.properties}` (`powercontrol_vtc22.tex:171-177`): `isCompact_feasibleSet`,
  `convex_feasibleSet`, `downwardComprehensive_feasibleSet`, `nonempty_interior_feasibleSet`.
* `\label{remark.norm}`, `\label{eq.norm}` (`powercontrol_vtc22.tex:179-187`): `constraintNorm`,
  `isMonotoneNorm_constraintNorm`, `feasibleSet_eq_nonneg_unitBall`.
* Examples 1–2 (`powercontrol_vtc22.tex:189-201`): `constraintNorm_one_eq_piNorm`,
  `constraintNorm_allOnes_eq_l1Norm`.
* `\label{eq:P2}` (`powercontrol_vtc22.tex:204-214`): `scaledMatrix`, `scaledNoise`, `IsP2Feasible`,
  `IsP2Solution`.
* `\label{proposition.epigraph}` (`powercontrol_vtc22.tex:216-220`): `isP1Solution_of_isP2Solution`.
* `\label{proposition.main}`, `\label{eq:Mn}`
  (`powercontrol_vtc22.tex:227-276`): `augmentedMatrix`, `optimalUtility`, `optimalPower`,
  `existsUnique_isP2Solution_closedForm`, `isP1Solution_optimalPower`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_00429

open Filter Set Topology
open scoped BigOperators Matrix NNReal

/-! ### 1. Problem (P1), feasible set, and Assumption 1 -/

section ProblemP1

variable {ι κ : Type*}

/-- The polyhedral feasible set of power allocations
`S := {p ∈ ℝ_+^ι | ∀ n ∈ κ, a_nᵀ p ≤ pMax}` for constraint matrix `A : Matrix ι κ ℝ`
(whose `n`-th column is `a_n`) and power budget `pMax`. -/
def feasibleSet [Fintype ι] (A : Matrix ι κ ℝ) (pMax : ℝ) : Set (ι → ℝ) :=
  {p | p ∈ OrthantMonotone.nonnegOrthant ι ∧ ∀ n : κ, (Aᵀ *ᵥ p) n ≤ pMax}

/-- Definitional expansion of `feasibleSet`. -/
theorem feasibleSet_def [Fintype ι] (A : Matrix ι κ ℝ) (pMax : ℝ) :
    feasibleSet A pMax =
      {p | p ∈ OrthantMonotone.nonnegOrthant ι ∧ ∀ n : κ, (Aᵀ *ᵥ p) n ≤ pMax} := rfl

@[simp, grind =]
theorem mem_feasibleSet_iff [Fintype ι] {A : Matrix ι κ ℝ} {pMax : ℝ} {p : ι → ℝ} :
    p ∈ feasibleSet A pMax ↔
      p ∈ OrthantMonotone.nonnegOrthant ι ∧ ∀ n : κ, (Aᵀ *ᵥ p) n ≤ pMax := Iff.rfl

/-- Per-user utility `b_k p_k / (c_kᵀ p + σ_k)` where column `k` of `C` is `c_k`, so
`c_kᵀ p = (Cᵀ *ᵥ p) k`. -/
noncomputable def userUtility [Fintype ι] (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ)
    (p : ι → ℝ) (k : ι) : ℝ :=
  b k * p k / ((Cᵀ *ᵥ p) k + σ k)

/-- Definitional expansion of `userUtility`. -/
theorem userUtility_def [Fintype ι] (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ)
    (p : ι → ℝ) :
    userUtility b C σ p = fun k ↦ b k * p k / ((Cᵀ *ᵥ p) k + σ k) := rfl

@[simp, grind =]
theorem userUtility_apply [Fintype ι] (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ)
    (p : ι → ℝ) (k : ι) :
    userUtility b C σ p k = b k * p k / ((Cᵀ *ᵥ p) k + σ k) := rfl

/-- Minimum utility `min_{k ∈ ι} b_k p_k / (c_kᵀ p + σ_k)` across all users. -/
noncomputable def minUtility [Fintype ι] [Nonempty ι] (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ)
    (p : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (userUtility b C σ p)

/-- Definitional expansion of `minUtility`. -/
theorem minUtility_def [Fintype ι] [Nonempty ι] (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ)
    (p : ι → ℝ) :
    minUtility b C σ p = Finset.univ.inf' Finset.univ_nonempty (userUtility b C σ p) := rfl

/-- A power allocation `pStar` solves Problem (P1) if it belongs to `feasibleSet A pMax` and
maximizes `minUtility b C σ` over `feasibleSet A pMax`. -/
def IsP1Solution [Fintype ι] [Nonempty ι] (A : Matrix ι κ ℝ) (b : ι → ℝ)
    (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) (pStar : ι → ℝ) : Prop :=
  pStar ∈ feasibleSet A pMax ∧ ∀ p ∈ feasibleSet A pMax, minUtility b C σ p ≤ minUtility b C σ pStar

/-- Definitional expansion of `IsP1Solution`. -/
theorem isP1Solution_def [Fintype ι] [Nonempty ι] (A : Matrix ι κ ℝ) (b : ι → ℝ)
    (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) (pStar : ι → ℝ) :
    IsP1Solution A b C σ pMax pStar ↔
      pStar ∈ feasibleSet A pMax ∧
        ∀ p ∈ feasibleSet A pMax, minUtility b C σ p ≤ minUtility b C σ pStar := Iff.rfl

/-- Standing power-constraint assumption: the feasible set `feasibleSet A pMax` is bounded and
contains a strictly positive power allocation. -/
def PowerConstraintAssumption [Fintype ι] (A : Matrix ι κ ℝ) (pMax : ℝ) : Prop :=
  Bornology.IsBounded (feasibleSet A pMax) ∧ (feasibleSet A pMax ∩ posOrthant ι).Nonempty

/-- Definitional expansion of `PowerConstraintAssumption`. -/
theorem powerConstraintAssumption_def [Fintype ι] (A : Matrix ι κ ℝ) (pMax : ℝ) :
    PowerConstraintAssumption A pMax ↔
      Bornology.IsBounded (feasibleSet A pMax) ∧ (feasibleSet A pMax ∩ posOrthant ι).Nonempty :=
  Iff.rfl

/-- Characterization of `PowerConstraintAssumption`: for an entrywise nonnegative constraint
matrix `A` and positive budget `pMax > 0`, the feasible set is bounded and meets the positive
orthant if and only if every row of `A` has a strictly positive entry. -/
theorem powerConstraintAssumption_iff_exists_pos_entry [Fintype ι] [Finite κ]
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) {pMax : ℝ} (hpMax : 0 < pMax) :
    PowerConstraintAssumption A pMax ↔ ∀ k : ι, ∃ n : κ, 0 < A k n := by
  classical
  cases nonempty_fintype κ
  constructor
  · rintro ⟨hbdd, -⟩ k
    by_contra hno
    push Not at hno
    have hzero : ∀ n : κ, A k n = 0 := fun n ↦ le_antisymm (hno n) (hA k n)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    set t : ℝ := max R 0 + 1
    have ht_pos : 0 < t := by positivity
    let p : ι → ℝ := t • Pi.single k (1 : ℝ)
    have hpS : p ∈ feasibleSet A pMax := by
      refine ⟨fun j ↦ ?_, fun n ↦ ?_⟩
      · by_cases hjk : j = k
        · subst hjk; simp [p, ht_pos.le]
        · simp [p, hjk]
      · have hdot : (Aᵀ *ᵥ p) n = 0 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, p, Pi.smul_apply,
            smul_eq_mul]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hjk : j = k
          · subst hjk; simp [hzero n]
          · simp [hjk]
        rw [hdot]
        exact hpMax.le
    have hnorm : ‖p‖ ≤ R := by
      have hmem := hR hpS
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    have htk : t ≤ ‖p‖ := by
      have hle := norm_le_pi_norm p k
      simpa [p, Real.norm_of_nonneg ht_pos.le] using hle
    have hRlt : R < t := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
    linarith
  · intro hcol
    refine ⟨?_, ?_⟩
    · rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)]
      choose n hn using hcol
      let B : ℝ := ∑ k : ι, pMax / A k (n k)
      have hB : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ div_nonneg hpMax.le (hn k).le
      refine ⟨B, fun p hp ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB]
      intro k
      rw [Real.norm_of_nonneg (hp.1 k)]
      have hterm : A k (n k) * p k ≤ (Aᵀ *ᵥ p) (n k) := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
          Finset.single_le_sum (f := fun j ↦ A j (n k) * p j)
            (fun j _ ↦ mul_nonneg (hA j (n k)) (hp.1 j)) (Finset.mem_univ k)
      have hpk_le : p k ≤ pMax / A k (n k) :=
        (le_div_iff₀ (hn k)).mpr (by simpa [mul_comm] using hterm.trans (hp.2 (n k)))
      exact hpk_le.trans (Finset.single_le_sum (fun j _ ↦ div_nonneg hpMax.le (hn j).le)
        (Finset.mem_univ k))
    · let S_tot : ℝ := ∑ n : κ, ∑ k : ι, A k n
      have hS_tot : 0 ≤ S_tot :=
        Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun k _ ↦ hA k n
      let ε : ℝ := pMax / (S_tot + 1)
      have hε : 0 < ε := div_pos hpMax (by linarith)
      refine ⟨fun _ ↦ ε, ⟨fun _ ↦ hε.le, fun n ↦ ?_⟩, fun _ ↦ hε⟩
      have hsum_le : ∑ k : ι, A k n ≤ S_tot :=
        Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg fun k _ ↦ hA k m) (Finset.mem_univ n)
      have hmul : (Aᵀ *ᵥ fun _ ↦ ε) n = (∑ k : ι, A k n) * ε := by
        simp [Matrix.mulVec, dotProduct, Finset.sum_mul]
      rw [hmul]
      calc (∑ k : ι, A k n) * ε ≤ S_tot * ε := mul_le_mul_of_nonneg_right hsum_le hε.le
        _ ≤ (S_tot + 1) * (pMax / (S_tot + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) hε.le
        _ = pMax := mul_div_cancel₀ pMax (by linarith)

/-- `PowerConstraintAssumption A pMax` is independent of the choice of positive budget `pMax`. -/
theorem powerConstraintAssumption_iff_of_pos [Fintype ι] [Finite κ]
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    PowerConstraintAssumption A p₁ ↔ PowerConstraintAssumption A p₂ := by
  rw [powerConstraintAssumption_iff_exists_pos_entry hA hp₁,
    powerConstraintAssumption_iff_exists_pos_entry hA hp₂]

/-! ### 2. Topological, convexity, and induced-norm properties of `feasibleSet` -/

/-- The feasible set `feasibleSet A pMax` is closed in `ι → ℝ`. -/
theorem isClosed_feasibleSet [Fintype ι] (A : Matrix ι κ ℝ) (pMax : ℝ) :
    IsClosed (feasibleSet A pMax) := by
  have heq : feasibleSet A pMax =
      OrthantMonotone.nonnegOrthant ι ∩ ⋂ n : κ, {p : ι → ℝ | (Aᵀ *ᵥ p) n ≤ pMax} := by
    ext p
    simp [feasibleSet]
  rw [heq]
  refine (OrthantMonotone.isClosed_nonnegOrthant ι).inter (isClosed_iInter fun n ↦ ?_)
  exact isClosed_le ((continuous_apply n).comp (continuous_const.matrix_mulVec continuous_id))
    continuous_const

/-- The feasible set `feasibleSet A pMax` is compact under `PowerConstraintAssumption`. -/
theorem isCompact_feasibleSet [Fintype ι] {A : Matrix ι κ ℝ} {pMax : ℝ}
    (hAssump : PowerConstraintAssumption A pMax) : IsCompact (feasibleSet A pMax) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_feasibleSet A pMax) hAssump.1

/-- The feasible set `feasibleSet A pMax` is convex. -/
theorem convex_feasibleSet [Fintype ι] (A : Matrix ι κ ℝ) (pMax : ℝ) :
    Convex ℝ (feasibleSet A pMax) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hp.1 k)) (mul_nonneg hb (hq.1 k)), fun n ↦ ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc a * (Aᵀ *ᵥ p) n + b * (Aᵀ *ᵥ q) n
      ≤ a * pMax + b * pMax :=
        add_le_add (mul_le_mul_of_nonneg_left (hp.2 n) ha) (mul_le_mul_of_nonneg_left (hq.2 n) hb)
    _ = pMax := by linear_combination pMax * hab

/-- The feasible set `feasibleSet A pMax` is downward comprehensive on the nonnegative orthant. -/
theorem downwardComprehensive_feasibleSet [Fintype ι] {A : Matrix ι κ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {pMax : ℝ} {q p : ι → ℝ}
    (hq : q ∈ OrthantMonotone.nonnegOrthant ι) (hp : p ∈ feasibleSet A pMax)
    (hqp : ∀ k, q k ≤ p k) : q ∈ feasibleSet A pMax := by
  refine ⟨hq, fun n ↦ ?_⟩
  have hle : (Aᵀ *ᵥ q) n ≤ (Aᵀ *ᵥ p) n := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hqp k) (hA k n)
  exact hle.trans (hp.2 n)

/-- Under `PowerConstraintAssumption`, the feasible set `feasibleSet A pMax` has nonempty
interior. -/
theorem nonempty_interior_feasibleSet [Fintype ι] {A : Matrix ι κ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {pMax : ℝ} (hAssump : PowerConstraintAssumption A pMax) :
    (interior (feasibleSet A pMax)).Nonempty := by
  obtain ⟨p, hpS, hpPos⟩ := hAssump.2
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨p, ?_⟩
    have huniv : feasibleSet A pMax = Set.univ := by
      ext q
      simp only [mem_feasibleSet_iff, mem_univ, iff_true]
      have hqp : q = p := Subsingleton.elim q p
      exact hqp ▸ hpS
    rw [huniv, interior_univ]
    trivial
  · set ε : ℝ := (1 / 2 : ℝ) * Finset.univ.inf' Finset.univ_nonempty p
    have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty p :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hpPos k
    have hε_pos : 0 < ε := by positivity
    refine ⟨(1 / 2 : ℝ) • p, mem_interior.mpr ⟨Metric.ball ((1 / 2 : ℝ) • p) ε, ?_,
      Metric.isOpen_ball, Metric.mem_ball_self hε_pos⟩⟩
    intro q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have hq_bounds : ∀ k : ι, 0 ≤ q k ∧ q k ≤ p k := fun k ↦ by
      have hdiff : |q k - (1 / 2 : ℝ) * p k| < ε := by
        have h1 : ‖q k - (1 / 2 : ℝ) * p k‖ ≤ ‖q - (1 / 2 : ℝ) • p‖ := by
          simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
            norm_le_pi_norm (q - (1 / 2 : ℝ) • p) k
        rw [Real.norm_eq_abs] at h1
        exact h1.trans_lt hq
      have hε_le : ε ≤ (1 / 2 : ℝ) * p k :=
        mul_le_mul_of_nonneg_left (Finset.inf'_le p (Finset.mem_univ k)) (by norm_num)
      have habs := abs_lt.mp (hdiff.trans_le hε_le)
      constructor <;> linarith
    exact downwardComprehensive_feasibleSet hA (fun k ↦ (hq_bounds k).1) hpS
      (fun k ↦ (hq_bounds k).2)

/-- The scaled polyhedral seminorm `‖p‖_⋆ := pMax⁻¹ * max_n a_nᵀ |p|` induced by the linear power
constraints `(A, pMax)`. -/
noncomputable def constraintNorm [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (pMax : ℝ) (hpMax : 0 < pMax) : Seminorm ℝ (ι → ℝ) :=
  NNReal.mk pMax⁻¹ (inv_nonneg.mpr hpMax.le) • Optimization.polyhedralMaxSeminorm A hA

/-- Definitional expansion of `constraintNorm`. -/
theorem constraintNorm_def [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (pMax : ℝ) (hpMax : 0 < pMax) :
    constraintNorm A hA pMax hpMax =
      NNReal.mk pMax⁻¹ (inv_nonneg.mpr hpMax.le) • Optimization.polyhedralMaxSeminorm A hA := rfl

@[simp, grind =]
theorem constraintNorm_apply [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (pMax : ℝ) (hpMax : 0 < pMax) (p : ι → ℝ) :
    constraintNorm A hA pMax hpMax p = pMax⁻¹ * Optimization.polyhedralMaxSeminorm A hA p := rfl

/-- Explicit maximum formula for `constraintNorm` when the constraint index set `κ` is nonempty. -/
theorem constraintNorm_eq_sup' [Fintype ι] [Fintype κ] [Nonempty κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (pMax : ℝ) (hpMax : 0 < pMax) (p : ι → ℝ) :
    constraintNorm A hA pMax hpMax p =
      pMax⁻¹ * Finset.univ.sup' Finset.univ_nonempty (fun n : κ ↦ ∑ k : ι, A k n * |p k|) := by
  rw [constraintNorm_apply, Optimization.polyhedralMaxSeminorm_eq_sup']

/-- Under `PowerConstraintAssumption A pMax`, `constraintNorm` is a monotone norm on `ι → ℝ`. -/
theorem isMonotoneNorm_constraintNorm [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {pMax : ℝ} (hpMax : 0 < pMax)
    (hAssump : PowerConstraintAssumption A pMax) :
    Optimization.IsMonotoneNorm (constraintNorm A hA pMax hpMax) := by
  have hcol := (powerConstraintAssumption_iff_exists_pos_entry hA hpMax).mp hAssump
  have hbase := Optimization.isMonotoneNorm_polyhedralMaxSeminorm A hA hcol
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [constraintNorm_apply] at hx
    have h0 : Optimization.polyhedralMaxSeminorm A hA x = 0 :=
      (mul_eq_zero.mp hx).resolve_left (inv_pos.mpr hpMax).ne'
    exact hbase.eq_zero_of_apply_eq_zero h0
  · rw [constraintNorm_apply, constraintNorm_apply]
    exact mul_le_mul_of_nonneg_left (hbase.le_of_forall_le hx hy hxy) (inv_nonneg.mpr hpMax.le)

/-- Equivalence of `feasibleSet A pMax` with the nonnegative unit ball of `constraintNorm`. -/
theorem feasibleSet_eq_nonneg_unitBall [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) {pMax : ℝ} (hpMax : 0 < pMax) :
    feasibleSet A pMax =
      {p : ι → ℝ | p ∈ OrthantMonotone.nonnegOrthant ι ∧ constraintNorm A hA pMax hpMax p ≤ 1} := by
  ext p
  simp only [mem_feasibleSet_iff, Set.mem_ofPred_eq, constraintNorm_apply]
  refine and_congr_right fun hp ↦ ?_
  rw [inv_mul_le_iff₀ hpMax, mul_one,
    Optimization.polyhedralMaxSeminorm_le_iff A hA p hpMax.le]
  refine forall_congr' fun n ↦ ?_
  have hsum : ∑ k : ι, A k n * |p k| = (Aᵀ *ᵥ p) n := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [abs_of_nonneg (hp k)]
  rw [hsum]

/-- For the identity constraint matrix `A = 1 : Matrix ι ι ℝ`, `constraintNorm` reduces to the
scaled `ℓ∞` norm `pMax⁻¹ * ‖p‖`. -/
theorem constraintNorm_one_eq_piNorm [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (h1 : ∀ i j, 0 ≤ (1 : Matrix ι ι ℝ) i j) {pMax : ℝ} (hpMax : 0 < pMax) (p : ι → ℝ) :
    constraintNorm (1 : Matrix ι ι ℝ) h1 pMax hpMax p = pMax⁻¹ * ‖p‖ := by
  rw [constraintNorm_eq_sup']
  congr 1
  have hcol : ∀ n : ι, ∑ k : ι, (1 : Matrix ι ι ℝ) k n * |p k| = |p n| := fun n ↦ by
    simp [Matrix.one_apply]
  simp_rw [hcol]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro k _
    simpa [Real.norm_eq_abs] using norm_le_pi_norm p k
  · have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun n : ι ↦ |p n|) := by
      obtain ⟨k₀⟩ := ‹Nonempty ι›
      exact (abs_nonneg (p k₀)).trans (Finset.le_sup' (fun n : ι ↦ |p n|) (Finset.mem_univ k₀))
    rw [pi_norm_le_iff_of_nonneg hsup_nn]
    intro k
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun n : ι ↦ |p n|) (Finset.mem_univ k)

/-- For a single all-ones constraint column (`Unique κ`), `constraintNorm` reduces to the scaled
`ℓ¹` norm `pMax⁻¹ * ∑ k, |p k|`. -/
theorem constraintNorm_allOnes_eq_l1Norm [Fintype ι] [Fintype κ] [Unique κ]
    (h1 : ∀ i j, 0 ≤ Matrix.of (fun (_ : ι) (_ : κ) ↦ (1 : ℝ)) i j)
    {pMax : ℝ} (hpMax : 0 < pMax) (p : ι → ℝ) :
    constraintNorm (Matrix.of fun (_ : ι) (_ : κ) ↦ (1 : ℝ)) h1 pMax hpMax p =
      pMax⁻¹ * ∑ k : ι, |p k| := by
  rw [constraintNorm_eq_sup']
  congr 1
  simp

end ProblemP1

/-! ### 3. Epigraph reformulation (Problem P2) and Proposition 3 -/

section ProblemP2

variable {ι κ : Type*}

/-- Scaled interference matrix `M := diag(b)⁻¹ Cᵀ`, with entry `(M) i j = (b i)⁻¹ * C j i`. -/
noncomputable def scaledMatrix (b : ι → ℝ) (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (b i)⁻¹ * C j i

/-- Definitional expansion of `scaledMatrix`. -/
theorem scaledMatrix_def (b : ι → ℝ) (C : Matrix ι ι ℝ) :
    scaledMatrix b C = Matrix.of fun i j ↦ (b i)⁻¹ * C j i := rfl

@[simp, grind =]
theorem scaledMatrix_apply (b : ι → ℝ) (C : Matrix ι ι ℝ) (i j : ι) :
    scaledMatrix b C i j = (b i)⁻¹ * C j i := rfl

/-- Matrix-product expression `scaledMatrix b C = diag(b⁻¹) * Cᵀ`. -/
theorem scaledMatrix_eq_diagonal_mul_transpose [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (C : Matrix ι ι ℝ) :
    scaledMatrix b C = Matrix.diagonal (fun k ↦ (b k)⁻¹) * Cᵀ := by
  ext i j
  simp [Matrix.diagonal_mul]

/-- Entrywise nonnegativity of `scaledMatrix b C`. -/
theorem scaledMatrix_nonneg {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (i j : ι) : 0 ≤ scaledMatrix b C i j :=
  mul_nonneg (inv_nonneg.mpr (hb i).le) (hC j i)

/-- Scaled noise vector `u := diag(b)⁻¹ σ`, with entry `u k = (b k)⁻¹ * σ k`. -/
noncomputable def scaledNoise (b : ι → ℝ) (σ : ι → ℝ) : ι → ℝ :=
  fun k ↦ (b k)⁻¹ * σ k

/-- Definitional expansion of `scaledNoise`. -/
theorem scaledNoise_def (b : ι → ℝ) (σ : ι → ℝ) :
    scaledNoise b σ = fun k ↦ (b k)⁻¹ * σ k := rfl

@[simp, grind =]
theorem scaledNoise_apply (b : ι → ℝ) (σ : ι → ℝ) (k : ι) :
    scaledNoise b σ k = (b k)⁻¹ * σ k := rfl

/-- Matrix-vector expression `scaledNoise b σ = diag(b⁻¹) *ᵥ σ`. -/
theorem scaledNoise_eq_diagonal_mulVec [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (σ : ι → ℝ) :
    scaledNoise b σ = Matrix.diagonal (fun k ↦ (b k)⁻¹) *ᵥ σ := by
  ext k
  simp [Matrix.mulVec_diagonal]

/-- Entrywise positivity of `scaledNoise b σ`. -/
theorem scaledNoise_pos {b : ι → ℝ} (hb : ∀ k, 0 < b k) {σ : ι → ℝ}
    (hσ : ∀ k, 0 < σ k) (k : ι) : 0 < scaledNoise b σ k :=
  mul_pos (inv_pos.mpr (hb k)) (hσ k)

/-- The affine interference mapping `T(p) := M p + u` associated with `(b, C, σ)`. -/
noncomputable def affineInterferenceMap [Fintype ι] (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ)
    (p : ι → ℝ) : ι → ℝ :=
  scaledMatrix b C *ᵥ p + scaledNoise b σ

/-- Definitional expansion of `affineInterferenceMap`. -/
theorem affineInterferenceMap_def [Fintype ι] (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) :
    affineInterferenceMap b C σ = fun p ↦ scaledMatrix b C *ᵥ p + scaledNoise b σ := rfl

@[simp, grind =]
theorem affineInterferenceMap_apply [Fintype ι] (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ)
    (p : ι → ℝ) :
    affineInterferenceMap b C σ p = scaledMatrix b C *ᵥ p + scaledNoise b σ := rfl

/-- Coordinatewise expression of `affineInterferenceMap`. -/
theorem affineInterferenceMap_coord [Fintype ι] (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ)
    (p : ι → ℝ) (k : ι) :
    affineInterferenceMap b C σ p k = (b k)⁻¹ * ((Cᵀ *ᵥ p) k + σ k) := by
  simp only [affineInterferenceMap_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    scaledMatrix_apply, scaledNoise_apply, Matrix.transpose_apply, mul_add]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

/-- The affine mapping `p ↦ M p + u` is a continuous standard interference function on the
nonnegative orthant whenever `b > 0`, `C ≥ 0`, and `σ > 0`. -/
theorem isStandardInterference_affineInterferenceMap [Fintype ι] [Nonempty ι] {b : ι → ℝ}
    (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) :
    Optimization.IsStandardInterference (affineInterferenceMap b C σ) := by
  refine ⟨fun x hx k ↦ ?_, fun y x _ hxy k ↦ ?_, fun x α _ hα k ↦ ?_⟩
  · rw [affineInterferenceMap_apply, Pi.add_apply]
    have hMx : 0 ≤ (scaledMatrix b C *ᵥ x) k :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (scaledMatrix_nonneg hb hC k j) (hx j)
    linarith [scaledNoise_pos hb hσ k]
  · simp only [affineInterferenceMap_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
    have hsum : ∑ j : ι, scaledMatrix b C k j * x j ≤ ∑ j : ι, scaledMatrix b C k j * y j :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hxy j) (scaledMatrix_nonneg hb hC k j)
    linarith
  · simp only [affineInterferenceMap_apply, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, mul_add]
    have hu : 0 < scaledNoise b σ k := scaledNoise_pos hb hσ k
    nlinarith

/-- Continuity of `affineInterferenceMap`. -/
theorem continuous_affineInterferenceMap [Fintype ι] (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) :
    Continuous (affineInterferenceMap b C σ) :=
  (continuous_const.matrix_mulVec continuous_id).add continuous_const

/-- Feasibility predicate for Problem (P2): `(t, p) ∈ ℝ_+ × ℝ_{++}^ι` satisfies
`p = t • (M p + u)` and `‖p‖_⋆ ≤ 1`. -/
def IsP2Feasible [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) (hpMax : 0 < pMax)
    (pair : ℝ × (ι → ℝ)) : Prop :=
  0 ≤ pair.1 ∧ pair.2 ∈ posOrthant ι ∧
    pair.2 = pair.1 • affineInterferenceMap b C σ pair.2 ∧
    constraintNorm A hA pMax hpMax pair.2 ≤ 1

/-- Definitional expansion of `IsP2Feasible`. -/
theorem isP2Feasible_def [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) (hpMax : 0 < pMax)
    (pair : ℝ × (ι → ℝ)) :
    IsP2Feasible A hA b C σ pMax hpMax pair ↔
      0 ≤ pair.1 ∧ pair.2 ∈ posOrthant ι ∧
        pair.2 = pair.1 • affineInterferenceMap b C σ pair.2 ∧
        constraintNorm A hA pMax hpMax pair.2 ≤ 1 := Iff.rfl

/-- Optimality predicate for Problem (P2): `pair` is feasible and maximizes `pair.1` among all
feasible pairs. -/
def IsP2Solution [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) (hpMax : 0 < pMax)
    (pair : ℝ × (ι → ℝ)) : Prop :=
  IsP2Feasible A hA b C σ pMax hpMax pair ∧
    ∀ q : ℝ × (ι → ℝ), IsP2Feasible A hA b C σ pMax hpMax q → q.1 ≤ pair.1

/-- Definitional expansion of `IsP2Solution`. -/
theorem isP2Solution_def [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) (hpMax : 0 < pMax)
    (pair : ℝ × (ι → ℝ)) :
    IsP2Solution A hA b C σ pMax hpMax pair ↔
      IsP2Feasible A hA b C σ pMax hpMax pair ∧
        ∀ q : ℝ × (ι → ℝ), IsP2Feasible A hA b C σ pMax hpMax q → q.1 ≤ pair.1 := Iff.rfl

/-- Any feasible pair `(t, p)` for Problem (P2) on a nonempty index set has strictly positive
utility `0 < t`. -/
theorem IsP2Feasible.fst_pos [Fintype ι] [Nonempty ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {hA : ∀ i j, 0 ≤ A i j} {b : ι → ℝ} {C : Matrix ι ι ℝ} {σ : ι → ℝ}
    {pMax : ℝ} {hpMax : 0 < pMax} {pair : ℝ × (ι → ℝ)}
    (h : IsP2Feasible A hA b C σ pMax hpMax pair) : 0 < pair.1 := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  exact h.1.lt_of_ne' fun h0 ↦ by
    have := congrFun h.2.2.1 k₀
    rw [h0, zero_smul, Pi.zero_apply] at this
    linarith [h.2.1 k₀]

/-- Epigraph reduction: if `(tStar, pStar)` solves the epigraph power control problem
(`IsP2Solution`), then `pStar` solves the max-min power control problem (`IsP1Solution`) and every
user achieves utility `tStar`, so the optimal minimum utility equals `tStar`. -/
theorem isP1Solution_of_isP2Solution [Fintype ι] [Nonempty ι] [Fintype κ]
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) {b : ι → ℝ} (hb : ∀ k, 0 < b k)
    {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k)
    {pMax : ℝ} (hpMax : 0 < pMax) {tStar : ℝ} {pStar : ι → ℝ}
    (hsol : IsP2Solution A hA b C σ pMax hpMax (tStar, pStar)) :
    IsP1Solution A b C σ pMax pStar ∧
      minUtility b C σ pStar = tStar ∧
      ∀ k : ι, userUtility b C σ pStar k = tStar := by
  have htStar_pos : 0 < tStar := hsol.1.fst_pos
  have hpStar_feas : pStar ∈ feasibleSet A pMax := by
    rw [feasibleSet_eq_nonneg_unitBall A hA hpMax]
    exact ⟨posOrthant_subset_nonnegOrthant ι hsol.1.2.1, hsol.1.2.2.2⟩
  have hutil_eq : ∀ k : ι, userUtility b C σ pStar k = tStar := fun k ↦ by
    have hden_pos : 0 < (Cᵀ *ᵥ pStar) k + σ k := by
      have hCp : 0 ≤ (Cᵀ *ᵥ pStar) k :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC j k) (hsol.1.2.1 j).le
      linarith [hσ k]
    have hcoord := congrFun hsol.1.2.2.1 k
    rw [Pi.smul_apply, smul_eq_mul, affineInterferenceMap_coord] at hcoord
    rw [userUtility_apply, div_eq_iff hden_pos.ne']
    have hbk_ne : b k ≠ 0 := (hb k).ne'
    have hmul := congrArg (fun z : ℝ ↦ b k * z) hcoord
    dsimp only at hmul
    rw [mul_left_comm, ← mul_assoc (b k), mul_inv_cancel₀ hbk_ne, one_mul] at hmul
    linarith
  have hmin_eq : minUtility b C σ pStar = tStar := by
    rw [minUtility_def]
    refine le_antisymm ?_ ?_
    · obtain ⟨k₀⟩ := ‹Nonempty ι›
      exact (Finset.inf'_le (userUtility b C σ pStar) (Finset.mem_univ k₀)).trans_eq (hutil_eq k₀)
    · exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ (hutil_eq k).ge
  refine ⟨⟨hpStar_feas, fun p hp ↦ ?_⟩, hmin_eq, hutil_eq⟩
  rw [hmin_eq]
  set t : ℝ := minUtility b C σ p
  rcases le_or_gt t 0 with ht_le | ht_pos
  · exact ht_le.trans htStar_pos.le
  · have hden_pos : ∀ k : ι, 0 < (Cᵀ *ᵥ p) k + σ k := fun k ↦ by
      have hCp : 0 ≤ (Cᵀ *ᵥ p) k :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC j k) (hp.1 j)
      linarith [hσ k]
    have ht_le_util : ∀ k : ι, t ≤ userUtility b C σ p k := fun k ↦
      Finset.inf'_le (userUtility b C σ p) (Finset.mem_univ k)
    have hle_p : ∀ k : ι, t * affineInterferenceMap b C σ p k ≤ p k := fun k ↦ by
      have h1 : t * ((Cᵀ *ᵥ p) k + σ k) ≤ b k * p k :=
        (le_div_iff₀ (hden_pos k)).mp (ht_le_util k)
      rw [affineInterferenceMap_coord]
      have hbk : 0 < b k := hb k
      rw [mul_left_comm, inv_mul_le_iff₀ hbk]
      linarith
    have hT := isStandardInterference_affineInterferenceMap hb hC hσ
    let step : (ι → ℝ) → (ι → ℝ) := fun q ↦ t • affineInterferenceMap b C σ q
    let seq : ℕ → (ι → ℝ) := fun m ↦ step^[m] p
    have hseq_succ : ∀ m, seq (m + 1) = t • affineInterferenceMap b C σ (seq m) := fun m ↦
      Function.iterate_succ_apply' step m p
    have hseq_orth : ∀ m, seq m ∈ OrthantMonotone.nonnegOrthant ι := fun m ↦ by
      induction m with
      | zero => exact hp.1
      | succ m ih =>
        rw [hseq_succ]
        exact fun k ↦ mul_nonneg ht_pos.le (hT.pos (seq m) ih k).le
    have hseq_anti : Antitone seq := antitone_nat_of_succ_le fun m ↦ by
      induction m with
      | zero =>
        intro k
        rw [hseq_succ, Pi.smul_apply, smul_eq_mul]
        exact hle_p k
      | succ m ih =>
        intro k
        conv_lhs => rw [hseq_succ (m + 1)]
        conv_rhs => rw [hseq_succ m]
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (hT.mono (seq m) (seq (m + 1)) (hseq_orth (m + 1)) ih k) ht_pos.le
    have hseq_lower : ∀ m k, t * scaledNoise b σ k ≤ seq m k := fun m ↦ by
      induction m with
      | zero =>
        intro k
        have h0_le : affineInterferenceMap b C σ 0 k ≤ affineInterferenceMap b C σ p k :=
          hT.mono p 0 (OrthantMonotone.zero_mem_nonnegOrthant ι) hp.1 k
        have hT0 : affineInterferenceMap b C σ 0 k = scaledNoise b σ k := by
          simp [affineInterferenceMap_apply]
        rw [hT0] at h0_le
        exact (mul_le_mul_of_nonneg_left h0_le ht_pos.le).trans (hle_p k)
      | succ m ih =>
        intro k
        rw [hseq_succ, Pi.smul_apply, smul_eq_mul]
        have h0_le : affineInterferenceMap b C σ 0 k ≤ affineInterferenceMap b C σ (seq m) k :=
          hT.mono (seq m) 0 (OrthantMonotone.zero_mem_nonnegOrthant ι) (hseq_orth m) k
        have hT0 : affineInterferenceMap b C σ 0 k = scaledNoise b σ k := by
          simp [affineInterferenceMap_apply]
        rw [hT0] at h0_le
        exact mul_le_mul_of_nonneg_left h0_le ht_pos.le
    let pLim : ι → ℝ := fun k ↦ ⨅ m : ℕ, seq m k
    have hlim_tendsto : Tendsto seq atTop (𝓝 pLim) := by
      rw [tendsto_pi_nhds]
      intro k
      exact tendsto_atTop_ciInf (fun a b hab ↦ hseq_anti hab k)
        ⟨t * scaledNoise b σ k, by rintro _ ⟨m, rfl⟩; exact hseq_lower m k⟩
    have hpLim_pos : pLim ∈ posOrthant ι := fun k ↦
      (mul_pos ht_pos (scaledNoise_pos hb hσ k)).trans_le (le_ciInf fun m ↦ hseq_lower m k)
    have hpLim_le_p : ∀ k, pLim k ≤ p k := fun k ↦
      ciInf_le ⟨t * scaledNoise b σ k, by rintro _ ⟨m, rfl⟩; exact hseq_lower m k⟩ 0
    have hpLim_fixed : pLim = t • affineInterferenceMap b C σ pLim := by
      have h1 : Tendsto (fun m ↦ t • affineInterferenceMap b C σ (seq m)) atTop
          (𝓝 (t • affineInterferenceMap b C σ pLim)) :=
        (((continuous_affineInterferenceMap b C σ).const_smul t).continuousAt.tendsto).comp
          hlim_tendsto
      have h2 : Tendsto (fun m ↦ seq (m + 1)) atTop (𝓝 pLim) :=
        hlim_tendsto.comp (tendsto_add_atTop_nat 1)
      simp only [hseq_succ] at h2
      exact tendsto_nhds_unique h2 h1
    have hpLim_norm : constraintNorm A hA pMax hpMax pLim ≤ 1 := by
      have hpLim_S : pLim ∈ feasibleSet A pMax :=
        downwardComprehensive_feasibleSet hA (posOrthant_subset_nonnegOrthant ι hpLim_pos)
          hp hpLim_le_p
      rw [feasibleSet_eq_nonneg_unitBall A hA hpMax] at hpLim_S
      exact hpLim_S.2
    exact hsol.2 (t, pLim) ⟨ht_pos.le, hpLim_pos, hpLim_fixed, hpLim_norm⟩

end ProblemP2

/-! ### 4. Closed-form spectral radius solution (Proposition 4) -/

section ClosedFormSolution

variable {ι κ : Type*}

/-- Augmented nonnegative matrix `M_n := M + pMax⁻¹ * u * a_nᵀ` associated with constraint
`n : κ`. -/
noncomputable def augmentedMatrix (A : Matrix ι κ ℝ) (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ)
    (pMax : ℝ) (n : κ) : Matrix ι ι ℝ :=
  scaledMatrix b C + pMax⁻¹ • Matrix.vecMulVec (scaledNoise b σ) (fun k ↦ A k n)

/-- Definitional expansion of `augmentedMatrix`. -/
theorem augmentedMatrix_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ)
    (pMax : ℝ) (n : κ) :
    augmentedMatrix A b C σ pMax n =
      scaledMatrix b C + pMax⁻¹ • Matrix.vecMulVec (scaledNoise b σ) (fun k ↦ A k n) := rfl

@[simp, grind =]
theorem augmentedMatrix_apply (A : Matrix ι κ ℝ) (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ)
    (pMax : ℝ) (n : κ) (i j : ι) :
    augmentedMatrix A b C σ pMax n i j =
      scaledMatrix b C i j + pMax⁻¹ * (scaledNoise b σ i * A j n) := rfl

/-- Entrywise nonnegativity of `augmentedMatrix`. -/
theorem augmentedMatrix_nonneg {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {b : ι → ℝ} (hb : ∀ k, 0 < b k) {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) {pMax : ℝ} (hpMax : 0 < pMax) (n : κ) (i j : ι) :
    0 ≤ augmentedMatrix A b C σ pMax n i j :=
  add_nonneg (scaledMatrix_nonneg hb hC i j)
    (mul_nonneg (inv_nonneg.mpr hpMax.le) (mul_nonneg (scaledNoise_pos hb hσ i).le (hA j n)))

/-- Action of `augmentedMatrix` on a vector `x : ι → ℝ`:
`M_n *ᵥ x = M *ᵥ x + (pMax⁻¹ * (Aᵀ *ᵥ x) n) • u`. -/
theorem augmentedMatrix_mulVec [Fintype ι] (A : Matrix ι κ ℝ) (b : ι → ℝ)
    (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) (n : κ) (x : ι → ℝ) :
    augmentedMatrix A b C σ pMax n *ᵥ x =
      scaledMatrix b C *ᵥ x + (pMax⁻¹ * (Aᵀ *ᵥ x) n) • scaledNoise b σ := by
  ext k
  simp only [augmentedMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  have hdot : (fun j ↦ A j n) ⬝ᵥ x = (Aᵀ *ᵥ x) n := rfl
  rw [hdot]
  ring

/-- Closed-form optimal utility `tStar := (max_{n ∈ κ} ρ(M_n))⁻¹`. -/
noncomputable def optimalUtility [Fintype ι] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty
    (fun n : κ ↦ (augmentedMatrix A b C σ pMax n).perronRoot))⁻¹

/-- Definitional expansion of `optimalUtility`. -/
theorem optimalUtility_def [Fintype ι] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) :
    optimalUtility A b C σ pMax =
      (Finset.univ.sup' Finset.univ_nonempty
        (fun n : κ ↦ (augmentedMatrix A b C σ pMax n).perronRoot))⁻¹ := rfl

/-- Closed-form optimal power vector `pStar := tStar • (1 - tStar • M)⁻¹ *ᵥ u`. -/
noncomputable def optimalPower [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) : ι → ℝ :=
  optimalUtility A b C σ pMax •
    ((1 - optimalUtility A b C σ pMax • scaledMatrix b C)⁻¹ *ᵥ scaledNoise b σ)

/-- Definitional expansion of `optimalPower`. -/
theorem optimalPower_def [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (C : Matrix ι ι ℝ) (σ : ι → ℝ) (pMax : ℝ) :
    optimalPower A b C σ pMax =
      optimalUtility A b C σ pMax •
        ((1 - optimalUtility A b C σ pMax • scaledMatrix b C)⁻¹ *ᵥ scaledNoise b σ) := rfl

private theorem existsUnique_isP2Solution_unit_norm [Fintype ι] [Nonempty ι] [Fintype κ]
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) {b : ι → ℝ} (hb : ∀ k, 0 < b k)
    {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k)
    {pMax : ℝ} (hpMax : 0 < pMax) (hAssump : PowerConstraintAssumption A pMax) :
    ∃ t₀ : ℝ, ∃ p₀ : ι → ℝ,
      (∃! pair : ℝ × (ι → ℝ), IsP2Solution A hA b C σ pMax hpMax pair) ∧
      IsP2Solution A hA b C σ pMax hpMax (t₀, p₀) ∧
      0 < t₀ ∧ p₀ ∈ posOrthant ι ∧ constraintNorm A hA pMax hpMax p₀ = 1 := by
  have hT := isStandardInterference_affineInterferenceMap hb hC hσ
  have hcont : ContinuousOn (affineInterferenceMap b C σ) (OrthantMonotone.nonnegOrthant ι) :=
    (continuous_affineInterferenceMap b C σ).continuousOn
  have hn := isMonotoneNorm_constraintNorm hA hpMax hAssump
  obtain ⟨⟨t₀, p₀⟩, hP2_sol, hP2_uniq⟩ :=
    Optimization.existsUnique_scaled_fixedPt_norm_le_one hT hcont hn
  obtain ⟨⟨lam₀, x₀⟩, ⟨hlam₀, hx₀_pos, hTx₀, hnx₀⟩, hce_uniq⟩ :=
    existsUnique_conditionalEigenvalue hT hcont hn
  have hP2_pair : IsP2Solution A hA b C σ pMax hpMax (t₀, p₀) := by
    refine ⟨⟨hP2_sol.1.1, hP2_sol.1.2.1, hP2_sol.1.2.2.1, hP2_sol.1.2.2.2⟩, fun q hq ↦ ?_⟩
    exact hP2_sol.2 q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hP2_exuniq : ∃! pair : ℝ × (ι → ℝ), IsP2Solution A hA b C σ pMax hpMax pair :=
    ⟨(t₀, p₀), hP2_pair, fun q hq ↦
      hP2_uniq q ⟨⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2⟩,
        fun r hr1 hr2 hr3 hr4 ↦ hq.2 r ⟨hr1, hr2, hr3, hr4⟩⟩⟩
  have hlam₀_inv_feas : IsP2Feasible A hA b C σ pMax hpMax (lam₀⁻¹, x₀) := by
    refine ⟨(inv_pos.mpr hlam₀).le, hx₀_pos, ?_, hnx₀.le⟩
    rw [hTx₀, smul_smul, inv_mul_cancel₀ hlam₀.ne', one_smul]
  have ht₀_le : t₀ ≤ lam₀⁻¹ := by
    have ht₀_pos : 0 < t₀ := hP2_pair.1.fst_pos
    have hTp₀ : affineInterferenceMap b C σ p₀ = t₀⁻¹ • p₀ := by
      calc affineInterferenceMap b C σ p₀
          = t₀⁻¹ • (t₀ • affineInterferenceMap b C σ p₀) := by
              rw [smul_smul, inv_mul_cancel₀ ht₀_pos.ne', one_smul]
        _ = t₀⁻¹ • p₀ := by rw [← hP2_pair.1.2.2.1]
    set c : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x₀ k / p₀ k)
    obtain ⟨k₁, _, hk₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ x₀ k / p₀ k)
    have hc_pos : 0 < c := by
      rw [show c = x₀ k₁ / p₀ k₁ from hk₁]
      exact div_pos (hx₀_pos k₁) (hP2_pair.1.2.1 k₁)
    have hle_c : ∀ k, x₀ k ≤ c * p₀ k := fun k ↦
      (div_le_iff₀ (hP2_pair.1.2.1 k)).mp
        (Finset.le_sup' (fun j ↦ x₀ j / p₀ j) (Finset.mem_univ k))
    have heq_k₁ : x₀ k₁ = c * p₀ k₁ := (div_eq_iff (hP2_pair.1.2.1 k₁).ne').mp hk₁.symm
    rcases le_or_gt c 1 with hc_le | hc_gt
    · have hle_one : ∀ k, x₀ k ≤ p₀ k := fun k ↦
        (hle_c k).trans (mul_le_of_le_one_left (hP2_pair.1.2.1 k).le hc_le)
      have hnp₀_ge : 1 ≤ constraintNorm A hA pMax hpMax p₀ := by
        rw [← hnx₀]
        exact hn.le_of_forall_le (posOrthant_subset_nonnegOrthant ι hx₀_pos)
          (posOrthant_subset_nonnegOrthant ι hP2_pair.1.2.1) hle_one
      have hnp₀_eq : constraintNorm A hA pMax hpMax p₀ = 1 :=
        le_antisymm hP2_pair.1.2.2.2 hnp₀_ge
      have heq1 := hce_uniq (lam₀, x₀) ⟨hlam₀, hx₀_pos, hTx₀, hnx₀⟩
      have heq2 := hce_uniq (t₀⁻¹, p₀) ⟨inv_pos.mpr ht₀_pos, hP2_pair.1.2.1, hTp₀, hnp₀_eq⟩
      have hinv : t₀⁻¹ = lam₀ := congrArg Prod.fst (heq2.trans heq1.symm)
      rw [← inv_inv t₀, hinv]
    · have hscal := hT.scalable p₀ c (posOrthant_subset_nonnegOrthant ι hP2_pair.1.2.1) hc_gt k₁
      have hmono := hT.mono (c • p₀) x₀ (posOrthant_subset_nonnegOrthant ι hx₀_pos) hle_c k₁
      rw [congrFun hTx₀ k₁, Pi.smul_apply, smul_eq_mul] at hmono
      rw [congrFun hTp₀ k₁, Pi.smul_apply, smul_eq_mul] at hscal
      have hlt_mul : lam₀ * x₀ k₁ < t₀⁻¹ * x₀ k₁ := by
        calc lam₀ * x₀ k₁ ≤ affineInterferenceMap b C σ (c • p₀) k₁ := hmono
          _ < c * (t₀⁻¹ * p₀ k₁) := hscal
          _ = t₀⁻¹ * (c * p₀ k₁) := by ring
          _ = t₀⁻¹ * x₀ k₁ := by rw [← heq_k₁]
      exact ((lt_inv_comm₀ hlam₀ ht₀_pos).mp (lt_of_mul_lt_mul_right hlt_mul (hx₀_pos k₁).le)).le
  have hpair_eq : (lam₀⁻¹, x₀) = (t₀, p₀) := by
    have hsol_x₀ : IsP2Solution A hA b C σ pMax hpMax (lam₀⁻¹, x₀) :=
      ⟨hlam₀_inv_feas, fun q hq ↦ (hP2_pair.2 q hq).trans ht₀_le⟩
    exact hP2_exuniq.unique hsol_x₀ hP2_pair
  have ht₀_eq : t₀ = lam₀⁻¹ := (congrArg Prod.fst hpair_eq).symm
  have hp₀_eq : p₀ = x₀ := (congrArg Prod.snd hpair_eq).symm
  exact ⟨t₀, p₀, hP2_exuniq, hP2_pair, ht₀_eq ▸ inv_pos.mpr hlam₀, hp₀_eq ▸ hx₀_pos, hp₀_eq ▸ hnx₀⟩

/-- Closed-form characterization of the epigraph power control solution: under
`PowerConstraintAssumption A pMax`, `IsP2Solution A hA b C σ pMax hpMax` admits a unique solution
`(tStar, pStar)` given in closed form by `tStar = optimalUtility A b C σ pMax > 0` and
`pStar = optimalPower A b C σ pMax ∈ posOrthant ι`. Moreover:
1. `(scaledMatrix b C).perronRoot < tStar⁻¹` and `1 - tStar • scaledMatrix b C` is invertible.
2. `constraintNorm A hA pMax hpMax pStar = 1`.
3. For every `n : κ` attaining `(augmentedMatrix A b C σ pMax n).perronRoot = tStar⁻¹`, `pStar`
   is an eigenvector of `augmentedMatrix A b C σ pMax n` with eigenvalue `tStar⁻¹`, and the
   corresponding eigenspace is 1-dimensional: every nonnegative eigenvector with unit
   `constraintNorm` equals `pStar` (and every real eigenvector with unit `constraintNorm` equals
   `pStar` or `-pStar`). -/
theorem existsUnique_isP2Solution_closedForm [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ]
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) {b : ι → ℝ} (hb : ∀ k, 0 < b k)
    {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k)
    {pMax : ℝ} (hpMax : 0 < pMax) (hAssump : PowerConstraintAssumption A pMax) :
    let tStar := optimalUtility A b C σ pMax
    let pStar := optimalPower A b C σ pMax
    (∃! pair : ℝ × (ι → ℝ), IsP2Solution A hA b C σ pMax hpMax pair) ∧
      IsP2Solution A hA b C σ pMax hpMax (tStar, pStar) ∧
      0 < tStar ∧ pStar ∈ posOrthant ι ∧
      constraintNorm A hA pMax hpMax pStar = 1 ∧
      (scaledMatrix b C).perronRoot < tStar⁻¹ ∧
      IsUnit (1 - tStar • scaledMatrix b C) ∧
      ∀ n : κ, (augmentedMatrix A b C σ pMax n).perronRoot = tStar⁻¹ →
        augmentedMatrix A b C σ pMax n *ᵥ pStar = tStar⁻¹ • pStar ∧
        (∀ x ∈ OrthantMonotone.nonnegOrthant ι,
          augmentedMatrix A b C σ pMax n *ᵥ x = tStar⁻¹ • x →
          constraintNorm A hA pMax hpMax x = 1 → x = pStar) ∧
        (∀ x : ι → ℝ,
          augmentedMatrix A b C σ pMax n *ᵥ x = tStar⁻¹ • x →
          constraintNorm A hA pMax hpMax x = 1 → x = pStar ∨ x = -pStar) := by
  obtain ⟨t₀, p₀, hP2_exuniq, hP2_pair, ht₀_pos, hp₀_pos, hnp₀⟩ :=
    existsUnique_isP2Solution_unit_norm hA hb hC hσ hpMax hAssump
  have hp₀_fixed : p₀ = t₀ • (scaledMatrix b C *ᵥ p₀ + scaledNoise b σ) := hP2_pair.1.2.2.1
  have hdot_le : ∀ n : κ, pMax⁻¹ * (Aᵀ *ᵥ p₀) n ≤ 1 := fun n ↦ by
    have hmem : p₀ ∈ feasibleSet A pMax := by
      rw [feasibleSet_eq_nonneg_unitBall A hA hpMax]
      exact ⟨posOrthant_subset_nonnegOrthant ι hp₀_pos, hnp₀.le⟩
    rw [inv_mul_le_iff₀ hpMax, mul_one]
    exact hmem.2 n
  obtain ⟨i, hi_eq⟩ := Optimization.exists_apply_eq_polyhedralMaxSeminorm A hA p₀
  have hi_dot : pMax⁻¹ * (Aᵀ *ᵥ p₀) i = 1 := by
    have hsum : ∑ k : ι, A k i * |p₀ k| = (Aᵀ *ᵥ p₀) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [abs_of_nonneg (hp₀_pos k).le]
    rw [← hsum, ← hi_eq]
    simpa [constraintNorm_apply] using hnp₀
  have hMp₀ : scaledMatrix b C *ᵥ p₀ + scaledNoise b σ = t₀⁻¹ • p₀ := by
    calc scaledMatrix b C *ᵥ p₀ + scaledNoise b σ
        = t₀⁻¹ • (t₀ • (scaledMatrix b C *ᵥ p₀ + scaledNoise b σ)) := by
            rw [smul_smul, inv_mul_cancel₀ ht₀_pos.ne', one_smul]
      _ = t₀⁻¹ • p₀ := by rw [← hp₀_fixed]
  have hMi_eig : augmentedMatrix A b C σ pMax i *ᵥ p₀ = t₀⁻¹ • p₀ := by
    rw [augmentedMatrix_mulVec, hi_dot, one_smul, hMp₀]
  have hMi_rho : (augmentedMatrix A b C σ pMax i).perronRoot = t₀⁻¹ :=
    perronRoot_eq_of_mulVec_eq (augmentedMatrix_nonneg hA hb hC hσ hpMax i) hp₀_pos hMi_eig
  have hMn_le : ∀ n : κ, (augmentedMatrix A b C σ pMax n).perronRoot ≤ t₀⁻¹ := fun n ↦ by
    refine perronRoot_le_of_mulVec_le (augmentedMatrix_nonneg hA hb hC hσ hpMax n)
      hp₀_pos fun k ↦ ?_
    rw [augmentedMatrix_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (pMax⁻¹ * (Aᵀ *ᵥ p₀) n) * scaledNoise b σ k ≤ 1 * scaledNoise b σ k :=
      mul_le_mul_of_nonneg_right (hdot_le n) (scaledNoise_pos hb hσ k).le
    have h2 : (scaledMatrix b C *ᵥ p₀) k + scaledNoise b σ k = t₀⁻¹ * p₀ k := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hMp₀ k
    linarith
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty
      (fun n : κ ↦ (augmentedMatrix A b C σ pMax n).perronRoot) = t₀⁻¹ := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ hMn_le n
    · rw [← hMi_rho]
      exact Finset.le_sup' (fun n : κ ↦ (augmentedMatrix A b C σ pMax n).perronRoot)
        (Finset.mem_univ i)
  have htStar_eq : optimalUtility A b C σ pMax = t₀ := by
    rw [optimalUtility_def, hsup_eq, inv_inv]
  have hM_rho_lt : (scaledMatrix b C).perronRoot < t₀⁻¹ := by
    refine perronRoot_lt_of_mulVec_lt (scaledMatrix_nonneg hb hC) (inv_pos.mpr ht₀_pos)
      hp₀_pos fun k ↦ ?_
    have h2 : (scaledMatrix b C *ᵥ p₀) k + scaledNoise b σ k = t₀⁻¹ * p₀ k := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hMp₀ k
    linarith [scaledNoise_pos hb hσ k]
  have hunit_shifted : IsUnit (t₀⁻¹ • (1 : Matrix ι ι ℝ) - scaledMatrix b C) :=
    Matrix.isUnit_smul_one_sub_of_perronRoot_lt hM_rho_lt
  have hfac : (1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C =
      t₀ • (t₀⁻¹ • (1 : Matrix ι ι ℝ) - scaledMatrix b C) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht₀_pos.ne', one_smul]
  have hunit_mat : IsUnit ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C) := by
    rw [hfac, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact ((IsUnit.mk0 t₀ ht₀_pos.ne').pow _).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hunit_shifted)
  have hlin_p₀ : ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C) *ᵥ p₀ = t₀ • scaledNoise b σ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have h := hp₀_fixed
    rw [smul_add] at h
    ext k
    have hk := congrFun h k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  have hp₀_formula : p₀ = t₀ • (((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)⁻¹ *ᵥ
      scaledNoise b σ) := by
    have hinv_mul : ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)⁻¹ *
        ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C) = 1 :=
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit_mat)
    calc p₀ = (1 : Matrix ι ι ℝ) *ᵥ p₀ := (Matrix.one_mulVec p₀).symm
      _ = (((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)⁻¹ *
            ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)) *ᵥ p₀ := by rw [hinv_mul]
      _ = ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)⁻¹ *ᵥ
            (((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C) *ᵥ p₀) := by rw [Matrix.mulVec_mulVec]
      _ = ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)⁻¹ *ᵥ (t₀ • scaledNoise b σ) := by
            rw [hlin_p₀]
      _ = t₀ • (((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)⁻¹ *ᵥ scaledNoise b σ) := by
            rw [Matrix.mulVec_smul]
  have hpStar_eq : optimalPower A b C σ pMax = p₀ := by
    rw [optimalPower_def, htStar_eq, ← hp₀_formula]
  dsimp only
  rw [htStar_eq, hpStar_eq]
  refine ⟨hP2_exuniq, hP2_pair, ht₀_pos, hp₀_pos, hnp₀, hM_rho_lt, hunit_mat, fun n hn_rho ↦ ?_⟩
  have hn_dot : pMax⁻¹ * (Aᵀ *ᵥ p₀) n = 1 := by
    by_contra hne
    have hlt : pMax⁻¹ * (Aᵀ *ᵥ p₀) n < 1 := (hdot_le n).lt_of_ne hne
    have hstrict : (augmentedMatrix A b C σ pMax n).perronRoot < t₀⁻¹ := by
      refine perronRoot_lt_of_mulVec_lt (augmentedMatrix_nonneg hA hb hC hσ hpMax n)
        (inv_pos.mpr ht₀_pos) hp₀_pos fun k ↦ ?_
      rw [augmentedMatrix_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (pMax⁻¹ * (Aᵀ *ᵥ p₀) n) * scaledNoise b σ k < 1 * scaledNoise b σ k :=
        mul_lt_mul_of_pos_right hlt (scaledNoise_pos hb hσ k)
      have h2 : (scaledMatrix b C *ᵥ p₀) k + scaledNoise b σ k = t₀⁻¹ * p₀ k := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hMp₀ k
      linarith
    linarith
  have hMn_eig : augmentedMatrix A b C σ pMax n *ᵥ p₀ = t₀⁻¹ • p₀ := by
    rw [augmentedMatrix_mulVec, hn_dot, one_smul, hMp₀]
  have heig_span : ∀ x : ι → ℝ, augmentedMatrix A b C σ pMax n *ᵥ x = t₀⁻¹ • x →
      x = (pMax⁻¹ * (Aᵀ *ᵥ x) n) • p₀ := fun x hx_eig ↦ by
    set c : ℝ := pMax⁻¹ * (Aᵀ *ᵥ x) n
    have hlin_x : ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C) *ᵥ x =
        c • (t₀ • scaledNoise b σ) := by
      have h1 : scaledMatrix b C *ᵥ x + c • scaledNoise b σ = t₀⁻¹ • x := by
        simpa [augmentedMatrix_mulVec, c] using hx_eig
      ext k
      have hk := congrFun h1 k
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      have ht₀_ne : t₀ ≠ 0 := ht₀_pos.ne'
      have hmul := congrArg (fun z : ℝ ↦ t₀ * z) hk
      rw [← mul_assoc t₀ t₀⁻¹, mul_inv_cancel₀ ht₀_ne, one_mul] at hmul
      linarith
    have hinv_mul : ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)⁻¹ *
        ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C) = 1 :=
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit_mat)
    calc x = (1 : Matrix ι ι ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)⁻¹ *
            ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)) *ᵥ x := by rw [hinv_mul]
      _ = ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)⁻¹ *ᵥ
            (((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = ((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)⁻¹ *ᵥ (c • (t₀ • scaledNoise b σ)) := by
            rw [hlin_x]
      _ = c • (t₀ • (((1 : Matrix ι ι ℝ) - t₀ • scaledMatrix b C)⁻¹ *ᵥ scaledNoise b σ)) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
      _ = c • p₀ := by rw [← hp₀_formula]
  refine ⟨hMn_eig, fun x hx_nn hx_eig hnx ↦ ?_, fun x hx_eig hnx ↦ ?_⟩
  · have hx_span := heig_span x hx_eig
    have hc_nn : 0 ≤ pMax⁻¹ * (Aᵀ *ᵥ x) n := by
      refine mul_nonneg (inv_nonneg.mpr hpMax.le) ?_
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA k n) (hx_nn k)
    have hnorm := congrArg (constraintNorm A hA pMax hpMax) hx_span
    rw [hnx, map_smul_eq_mul, Real.norm_of_nonneg hc_nn, hnp₀, mul_one] at hnorm
    rw [hx_span, ← hnorm, one_smul]
  · have hx_span := heig_span x hx_eig
    have hnorm := congrArg (constraintNorm A hA pMax hpMax) hx_span
    rw [hnx, map_smul_eq_mul, Real.norm_eq_abs, hnp₀, mul_one] at hnorm
    rcases eq_or_eq_neg_of_abs_eq hnorm.symm with hc | hc
    · left; rw [hx_span, hc, one_smul]
    · right; rw [hx_span, hc, neg_one_smul]

/-- Closed-form solution to the max-min power control problem: under
`PowerConstraintAssumption A pMax`, `optimalPower` satisfies `IsP1Solution` with optimal minimum
utility `optimalUtility`, and every user achieves utility `optimalUtility`. -/
theorem isP1Solution_optimalPower [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ]
    {A : Matrix ι κ ℝ} (hA : ∀ i j, 0 ≤ A i j) {b : ι → ℝ} (hb : ∀ k, 0 < b k)
    {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k)
    {pMax : ℝ} (hpMax : 0 < pMax) (hAssump : PowerConstraintAssumption A pMax) :
    IsP1Solution A b C σ pMax (optimalPower A b C σ pMax) ∧
      minUtility b C σ (optimalPower A b C σ pMax) = optimalUtility A b C σ pMax ∧
      ∀ k : ι, userUtility b C σ (optimalPower A b C σ pMax) k = optimalUtility A b C σ pMax := by
  have hmain := existsUnique_isP2Solution_closedForm hA hb hC hσ hpMax hAssump
  exact isP1Solution_of_isP2Solution hA hb hC hσ hpMax hmain.2.1

end ClosedFormSolution

end Papers.arxiv_2205_00429
