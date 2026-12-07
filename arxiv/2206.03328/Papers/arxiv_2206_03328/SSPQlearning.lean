module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaan Ul Haque, Vivek Borkar,
   "Concentration bounds for SSP Q-learning for average cost MDPs", arXiv:2206.03328 (v2),
   https://arxiv.org/abs/2206.03328. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_03328.SSPBellman

/-!
# Asynchronous SSP Q-Learning and RVI Q-Learning Operators

Formalizes the synchronous and asynchronous stochastic shortest path (SSP) Q-learning operators,
weighted supremum-norm contraction of the stationary-averaged asynchronous SSP drift with common
`π`-independent fixed point `Q_λ^*`, conditional-mean-zero martingale difference noise, and
synchronous and asynchronous relative value iteration (RVI) Q-learning from Sections 2.2, 3, and
5.1 of `arXiv:2206.03328v2`.

## Main declarations

* `Papers.«arxiv-2206.03328».sspQOp`,
  `Papers.«arxiv-2206.03328».norm_sspQOp_sub_le`,
  `Papers.«arxiv-2206.03328».sspQStar`,
  `Papers.«arxiv-2206.03328».inf'_sspQStar_eq_sspVStar`,
  `Papers.«arxiv-2206.03328».isAvgQFactorSol_sspQStar_optimalAverageCost`:
  synchronous SSP Q-operator contraction, unique fixed point `Q_λ^*`, projection to `V_λ^*`, and
  average-cost Q-factor optimality at `λ = β`.
* `Papers.«arxiv-2206.03328».sspSlowDrift`,
  `Papers.«arxiv-2206.03328».sspSlowDrift_sspQStar`,
  `Papers.«arxiv-2206.03328».sspSlowDrift_sspQStar_optimalAverageCost`,
  `Papers.«arxiv-2206.03328».abs_sspSlowDrift_sub_le`:
  slow-timescale drift `f(Q) = min_u Q(i₀, u)` and Lipschitz continuity.
* `Papers.«arxiv-2206.03328».sspAsyncDrift`,
  `Papers.«arxiv-2206.03328».sum_smul_sspAsyncDrift_sspQStar`,
  `Papers.«arxiv-2206.03328».norm_sum_smul_sspAsyncDrift_sub_le`,
  `Papers.«arxiv-2206.03328».sum_smul_sspAsyncDrift_eq_self_iff`,
  `Papers.«arxiv-2206.03328».sspAsyncMDS`,
  `Papers.«arxiv-2206.03328».sspAsync_step_eq`,
  `Papers.«arxiv-2206.03328».sum_mul_sspAsyncMDS_eq_zero`:
  faithful asynchronous SSP Q-learning drift and martingale difference noise, stationary-averaged
  weighted contraction, and `π`-independent fixed point `Q_λ^*`.
* `Papers.«arxiv-2206.03328».rviQOp`,
  `Papers.«arxiv-2206.03328».rviAsyncUpdate`,
  `Papers.«arxiv-2206.03328».rviQOp_fixedPoint_iff_isAvgQFactorSol`,
  `Papers.«arxiv-2206.03328».eq_optimalAverageCost_of_rviQOp_fixedPoint`,
  `Papers.«arxiv-2206.03328».exists_rviQOp_fixedPoint`:
  synchronous and asynchronous RVI Q-learning operators and fixed-point characterization.

## Source correspondence

* `main.tex` (`arXiv:2206.03328v2`):
  * Section 2.2 (lines 126–150) & Section 3 (`\label{Contraction}`, `\label{fixed_point}`,
    lines 185–190): `sspQOp`, `sspQStar`, `sspSlowDrift`, `sspAsyncDrift`, `sspAsyncMDS`,
    `norm_sum_smul_sspAsyncDrift_sub_le`, `sum_smul_sspAsyncDrift_eq_self_iff`,
    `sum_mul_sspAsyncMDS_eq_zero`.
  * Section 5.1 (`\label{RVI}`, `\label{a_stoc_RVI}`, lines 449–463): `rviQOp`, `rviAsyncUpdate`,
    `rviQOp_fixedPoint_iff_isAvgQFactorSol`, `eq_optimalAverageCost_of_rviQOp_fixedPoint`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2206_03328

section LocalHelpers

private lemma abs_inf'_sub_inf'_le_of_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f g : α → ℝ} {B : ℝ} (h : ∀ u ∈ s, |f u - g u| ≤ B) :
    |s.inf' hs f - s.inf' hs g| ≤ B := by
  obtain ⟨u₁, hu₁, hmin₁⟩ := Finset.exists_mem_eq_inf' hs f
  obtain ⟨u₂, hu₂, hmin₂⟩ := Finset.exists_mem_eq_inf' hs g
  rw [abs_sub_le_iff]
  exact ⟨by linarith [Finset.inf'_le f hu₂, (abs_sub_le_iff.mp (h u₂ hu₂)).1],
    by linarith [Finset.inf'_le g hu₁, (abs_sub_le_iff.mp (h u₁ hu₁)).2]⟩

private lemma inf'_sub_const {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) (c : ℝ) :
    s.inf' hs (fun u ↦ f u - c) = s.inf' hs f - c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, hmin⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hmin]
    exact Finset.inf'_le (fun v ↦ f v - c) hu
  · exact Finset.le_inf' hs _ fun u hu ↦ by linarith [Finset.inf'_le f hu]

end LocalHelpers

/-! ### 1. Synchronous SSP Q-Operator & Slow-Timescale Drift -/

section SSPQOperator

variable {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [Nonempty U]

/-- Synchronous SSP Q-operator on `WeightedSupFun (S × U) (sspQWeight hProp)`:
`(sspQOp Q)(i, u) = k(i, u) + ∑_{j ≠ i₀} P(i, u, j) min_v Q(j, v) - λ`. -/
noncomputable def sspQOp {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ)
    (Q : WeightedSupFun (S × U) (sspQWeight hProp)) :
    WeightedSupFun (S × U) (sspQWeight hProp) :=
  (WeightedSupFun.toFunLinearEquiv (S × U) (sspQWeight hProp)).symm fun p ↦
    k p.1 p.2 +
      (∑ j ∈ Finset.univ.erase i₀,
        P p.1 p.2 j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (j, v))) - lam

@[simp, grind =]
lemma sspQOp_apply {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ)
    (Q : WeightedSupFun (S × U) (sspQWeight hProp)) (p : S × U) :
    sspQOp hProp k lam Q p =
      k p.1 p.2 +
        (∑ j ∈ Finset.univ.erase i₀,
          P p.1 p.2 j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (j, v))) - lam := by
  rfl

/-- **Weighted supremum-norm contraction** of `sspQOp`:
`‖sspQOp hProp k lam Q₁ - sspQOp hProp k lam Q₂‖ ≤ sspContractionFactor hProp * ‖Q₁ - Q₂‖`. -/
theorem norm_sspQOp_sub_le {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ)
    (Q₁ Q₂ : WeightedSupFun (S × U) (sspQWeight hProp)) :
    ‖sspQOp hProp k lam Q₁ - sspQOp hProp k lam Q₂‖ ≤
      sspContractionFactor hProp * ‖Q₁ - Q₂‖ := by
  refine (WeightedSupFun.norm_le_iff
    (mul_nonneg (sspContractionFactor_nonneg hProp) (norm_nonneg _))).mpr fun p ↦ ?_
  have hmin_le : ∀ j : S,
      |Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₁ (j, v)) -
        Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₂ (j, v))| ≤
      ‖Q₁ - Q₂‖ * sspStateWeight hProp j := fun j ↦
    abs_inf'_sub_inf'_le_of_le Finset.univ_nonempty fun v _ ↦ by
      simpa only [WeightedSupFun.coe_sub, sspQWeight_apply] using
        WeightedSupFun.abs_apply_le_norm_mul (Q₁ - Q₂) (j, v)
  have hsub : (sspQOp hProp k lam Q₁ - sspQOp hProp k lam Q₂) p =
      ∑ j ∈ Finset.univ.erase i₀, P p.1 p.2 j *
        (Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₁ (j, v)) -
          Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₂ (j, v))) := by
    rw [WeightedSupFun.coe_sub, sspQOp_apply, sspQOp_apply]
    have hsum : (∑ j ∈ Finset.univ.erase i₀,
          P p.1 p.2 j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₁ (j, v))) -
        (∑ j ∈ Finset.univ.erase i₀,
          P p.1 p.2 j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₂ (j, v))) =
        ∑ j ∈ Finset.univ.erase i₀, P p.1 p.2 j *
          (Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₁ (j, v)) -
            Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₂ (j, v))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
    linarith
  rw [hsub, sspQWeight_apply]
  calc |∑ j ∈ Finset.univ.erase i₀, P p.1 p.2 j *
          (Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₁ (j, v)) -
            Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₂ (j, v)))|
      ≤ ∑ j ∈ Finset.univ.erase i₀, |P p.1 p.2 j *
          (Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₁ (j, v)) -
            Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₂ (j, v)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.univ.erase i₀, P p.1 p.2 j *
          |Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₁ (j, v)) -
            Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₂ (j, v))| :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hProp.isMDPTransitionKernel.nonneg p.1 p.2 j)]
    _ ≤ ∑ j ∈ Finset.univ.erase i₀, P p.1 p.2 j * (‖Q₁ - Q₂‖ * sspStateWeight hProp j) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hmin_le j) (hProp.isMDPTransitionKernel.nonneg p.1 p.2 j)
    _ = ‖Q₁ - Q₂‖ * ∑ j ∈ Finset.univ.erase i₀, P p.1 p.2 j * sspStateWeight hProp j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ‖Q₁ - Q₂‖ * (sspContractionFactor hProp * sspStateWeight hProp p.1) :=
        mul_le_mul_of_nonneg_left (sum_erase_mul_sspStateWeight_le hProp p.1 p.2) (norm_nonneg _)
    _ = sspContractionFactor hProp * ‖Q₁ - Q₂‖ * sspStateWeight hProp p.1 := by ring

/-- `ContractingWith` witness for `sspQOp hProp k lam`. -/
theorem contractingWith_sspQOp {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ) :
    ContractingWith ⟨sspContractionFactor hProp, sspContractionFactor_nonneg hProp⟩
      (sspQOp hProp k lam) :=
  ⟨by exact_mod_cast sspContractionFactor_lt_one hProp,
    LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_sspQOp_sub_le hProp k lam Q₁ Q₂⟩

/-- Unique fixed point `Q_λ^*` of `sspQOp hProp k lam`. -/
noncomputable def sspQStar {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ) :
    WeightedSupFun (S × U) (sspQWeight hProp) :=
  let _ : Nonempty (WeightedSupFun (S × U) (sspQWeight hProp)) := ⟨0⟩
  ContractingWith.fixedPoint (sspQOp hProp k lam) (contractingWith_sspQOp hProp k lam)

@[simp]
theorem sspQOp_sspQStar {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ) :
    sspQOp hProp k lam (sspQStar hProp k lam) = sspQStar hProp k lam :=
  let _ : Nonempty (WeightedSupFun (S × U) (sspQWeight hProp)) := ⟨0⟩
  (contractingWith_sspQOp hProp k lam).fixedPoint_isFixedPt

/-- Uniqueness of the fixed point of `sspQOp hProp k lam`. -/
theorem eq_sspQStar_of_fixedPt {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ)
    {Q : WeightedSupFun (S × U) (sspQWeight hProp)} (hQ : sspQOp hProp k lam Q = Q) :
    Q = sspQStar hProp k lam :=
  let _ : Nonempty (WeightedSupFun (S × U) (sspQWeight hProp)) := ⟨0⟩
  (contractingWith_sspQOp hProp k lam).fixedPoint_unique hQ

/-- Explicit formula relating `sspQStar` to `sspVStar`:
`sspQStar hProp k lam (i, u) = k i u + ∑_{j ≠ i₀} P i u j * sspVStar hProp k lam j - lam`. -/
theorem sspQStar_eq_of_sspVStar {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ) (p : S × U) :
    sspQStar hProp k lam p =
      k p.1 p.2 + (∑ j ∈ Finset.univ.erase i₀, P p.1 p.2 j * sspVStar hProp k lam j) - lam := by
  let Q' : WeightedSupFun (S × U) (sspQWeight hProp) :=
    (WeightedSupFun.toFunLinearEquiv (S × U) (sspQWeight hProp)).symm fun q ↦
      k q.1 q.2 + (∑ j ∈ Finset.univ.erase i₀, P q.1 q.2 j * sspVStar hProp k lam j) - lam
  have hmin : ∀ j : S, Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q' (j, v)) =
      sspVStar hProp k lam j := fun j ↦ (sspVStar_apply_eq hProp k lam j).symm
  have hfp : sspQOp hProp k lam Q' = Q' := by
    ext q; rw [sspQOp_apply]; simp_rw [hmin]; rfl
  rw [← eq_sspQStar_of_fixedPt hProp k lam hfp]
  rfl

/-- Actionwise minimum of `sspQStar` recovers `sspVStar`:
`min_v sspQStar hProp k lam (i, v) = sspVStar hProp k lam i`. -/
@[simp]
theorem inf'_sspQStar_eq_sspVStar {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ) (i : S) :
    Finset.univ.inf' Finset.univ_nonempty (fun v ↦ sspQStar hProp k lam (i, v)) =
      sspVStar hProp k lam i := by
  simp_rw [sspQStar_eq_of_sspVStar]
  exact (sspVStar_apply_eq hProp k lam i).symm

/-- At `β = optimalAverageCost hProp.isUnichainMDP k`, `sspQStar hProp k β` solves the
average-cost Q-factor optimality equation `IsAvgQFactorSol P k β`. -/
theorem isAvgQFactorSol_sspQStar_optimalAverageCost {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) :
    IsAvgQFactorSol P k (optimalAverageCost hProp.isUnichainMDP k)
      (sspQStar hProp k (optimalAverageCost hProp.isUnichainMDP k)) := by
  let β := optimalAverageCost hProp.isUnichainMDP k
  rw [isAvgQFactorSol_iff]
  intro i u
  simp_rw [inf'_sspQStar_eq_sspVStar]
  rw [sspQStar_eq_of_sspVStar hProp k β (i, u)]
  congr 2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    sspVStar_optimalAverageCost_i₀, mul_zero, zero_add]

end SSPQOperator

section SSPSlowDrift

variable {S U : Type*} [Fintype U] [Nonempty U]

/-- Slow-timescale drift `f(Q) = min_u Q(i₀, u)` of SSP Q-learning (`main.tex`, line 146). -/
noncomputable def sspSlowDrift {v : S × U → ℝ} (i₀ : S) (Q : WeightedSupFun (S × U) v) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u ↦ Q (i₀, u))

lemma sspSlowDrift_def {v : S × U → ℝ} (i₀ : S) (Q : WeightedSupFun (S × U) v) :
    sspSlowDrift i₀ Q = Finset.univ.inf' Finset.univ_nonempty (fun u ↦ Q (i₀, u)) := by
  rfl

@[simp, grind =]
lemma sspSlowDrift_apply {v : S × U → ℝ} (i₀ : S) (Q : WeightedSupFun (S × U) v) :
    sspSlowDrift i₀ Q = Finset.univ.inf' Finset.univ_nonempty (fun u ↦ Q (i₀, u)) := by
  rfl

/-- Along the fast fixed-point curve `sspQStar`, `sspSlowDrift i₀` evaluates to `sspVStar · i₀`. -/
theorem sspSlowDrift_sspQStar [Fintype S] [DecidableEq S] {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) (lam : ℝ) :
    sspSlowDrift i₀ (sspQStar hProp k lam) = sspVStar hProp k lam i₀ :=
  inf'_sspQStar_eq_sspVStar hProp k lam i₀

/-- Root property `f(Q_β^*) = 0` at `β = optimalAverageCost hProp.isUnichainMDP k`. -/
theorem sspSlowDrift_sspQStar_optimalAverageCost [Fintype S] [DecidableEq S]
    {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ) :
    sspSlowDrift i₀ (sspQStar hProp k (optimalAverageCost hProp.isUnichainMDP k)) = 0 := by
  rw [sspSlowDrift_sspQStar, sspVStar_optimalAverageCost_i₀]

/-- Lipschitz continuity of `sspSlowDrift i₀` on `WeightedSupFun (S × U) (sspQWeight hProp)` with
constant `L₄ = sspStateWeight hProp i₀`. -/
theorem abs_sspSlowDrift_sub_le [Fintype S] [DecidableEq S] {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀)
    (Q₁ Q₂ : WeightedSupFun (S × U) (sspQWeight hProp)) :
    |sspSlowDrift i₀ Q₁ - sspSlowDrift i₀ Q₂| ≤ sspStateWeight hProp i₀ * ‖Q₁ - Q₂‖ := by
  rw [sspSlowDrift_apply, sspSlowDrift_apply, mul_comm]
  exact abs_inf'_sub_inf'_le_of_le Finset.univ_nonempty fun u _ ↦ by
    simpa only [WeightedSupFun.coe_sub, sspQWeight_apply] using
      WeightedSupFun.abs_apply_le_norm_mul (Q₁ - Q₂) (i₀, u)

end SSPSlowDrift

/-! ### 2. Asynchronous SSP Q-Learning Drift, Contraction & Martingale Noise -/

section SSPAsyncQLearning

variable {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U] [Nonempty U]

/-- Faithful asynchronous SSP Q-learning fast-timescale drift `F(Q, y, λ)` corresponding to
equation (3a) (`main.tex`, lines 129–130, 137): updates coordinate `p = y` via `sspQOp` and
retains `Q(p)` on unvisited state-action pairs `p ≠ y`. -/
noncomputable def sspAsyncDrift {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ)
    (Q : WeightedSupFun (S × U) (sspQWeight hProp)) (y : S × U) (lam : ℝ) :
    WeightedSupFun (S × U) (sspQWeight hProp) :=
  (WeightedSupFun.toFunLinearEquiv (S × U) (sspQWeight hProp)).symm fun p ↦
    if y = p then sspQOp hProp k lam Q p else Q p

@[simp, grind =]
lemma sspAsyncDrift_apply {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ)
    (Q : WeightedSupFun (S × U) (sspQWeight hProp)) (y : S × U) (lam : ℝ) (p : S × U) :
    sspAsyncDrift hProp k Q y lam p = if y = p then sspQOp hProp k lam Q p else Q p := by
  rfl

/-- Pointwise identity
`(∑_y π(y) • sspAsyncDrift hProp k Q y lam) p = (1 - π p) Q p + π p (sspQOp Q p)`
for any distribution `π : S × U → ℝ` with `∑_y π(y) = 1`. -/
theorem sum_smul_sspAsyncDrift_apply {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ)
    {π : S × U → ℝ} (hπ_sum : ∑ y : S × U, π y = 1)
    (Q : WeightedSupFun (S × U) (sspQWeight hProp)) (lam : ℝ) (p : S × U) :
    (∑ y : S × U, π y • sspAsyncDrift hProp k Q y lam) p =
      (1 - π p) * Q p + π p * sspQOp hProp k lam Q p := by
  have hsum_apply : ∀ (t : Finset (S × U))
      (g : S × U → WeightedSupFun (S × U) (sspQWeight hProp)),
      (∑ y ∈ t, g y) p = ∑ y ∈ t, g y p := by
    intro t g
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, WeightedSupFun.coe_add, Finset.sum_insert hat, ih]
  rw [hsum_apply]
  have hrew : ∀ y : S × U, (π y • sspAsyncDrift hProp k Q y lam) p =
      π y * Q p + if y = p then π y * (sspQOp hProp k lam Q p - Q p) else 0 := fun y ↦ by
    rw [WeightedSupFun.coe_smul, sspAsyncDrift_apply]
    split_ifs <;> ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hπ_sum, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **Common `π`-independent fixed point (`\label{fixed_point}`, `main.tex`, line 189):** for any
weights `π : S × U → ℝ` summing to `1`, `sspQStar hProp k lam` is a fixed point of
`Q ↦ ∑_y π(y) • sspAsyncDrift hProp k Q y lam`. -/
theorem sum_smul_sspAsyncDrift_sspQStar {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ)
    {π : S × U → ℝ} (hπ_sum : ∑ y : S × U, π y = 1) (lam : ℝ) :
    ∑ y : S × U, π y • sspAsyncDrift hProp k (sspQStar hProp k lam) y lam =
      sspQStar hProp k lam := by
  ext p
  rw [sum_smul_sspAsyncDrift_apply hProp k hπ_sum, sspQOp_sspQStar]
  ring

/-- **Stationary-averaged weighted contraction (`\label{Contraction}`, `main.tex`, lines 185–190):**
for any strictly positive probability distribution `π : S × U → ℝ`, the averaged asynchronous SSP
drift `Q ↦ ∑_y π(y) • sspAsyncDrift hProp k Q y lam` is a weighted supremum-norm contraction with
modulus `α_π = 1 - (1 - sspContractionFactor hProp) * min_p π(p) ∈ [0, 1)`. -/
theorem norm_sum_smul_sspAsyncDrift_sub_le [Nonempty S] {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ)
    {π : S × U → ℝ} (hπ_pos : ∀ p, 0 < π p) (hπ_sum : ∑ p : S × U, π p = 1)
    (lam : ℝ) (Q₁ Q₂ : WeightedSupFun (S × U) (sspQWeight hProp)) :
    let π_min := Finset.univ.inf' Finset.univ_nonempty π
    let α_π := 1 - (1 - sspContractionFactor hProp) * π_min
    0 ≤ α_π ∧ α_π < 1 ∧
      ‖(∑ y : S × U, π y • sspAsyncDrift hProp k Q₁ y lam) -
          (∑ y : S × U, π y • sspAsyncDrift hProp k Q₂ y lam)‖ ≤
        α_π * ‖Q₁ - Q₂‖ := by
  intro π_min α_π
  let γ := sspContractionFactor hProp
  have hγ0 : 0 ≤ γ := sspContractionFactor_nonneg hProp
  have hγ1 : γ < 1 := sspContractionFactor_lt_one hProp
  have hπ_le_one : ∀ p : S × U, π p ≤ 1 := fun p ↦ by
    rw [← hπ_sum]
    exact Finset.single_le_sum (fun y _ ↦ (hπ_pos y).le) (Finset.mem_univ p)
  have hπ_min_pos : 0 < π_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hπ_pos p
  have hπ_min_le : π_min ≤ 1 := by
    obtain ⟨u₀⟩ := ‹Nonempty U›
    exact (Finset.inf'_le π (Finset.mem_univ (i₀, u₀))).trans (hπ_le_one (i₀, u₀))
  have hα_nn : 0 ≤ α_π := by dsimp only [α_π]; nlinarith
  have hα_lt : α_π < 1 := by dsimp only [α_π]; nlinarith
  refine ⟨hα_nn, hα_lt, (WeightedSupFun.norm_le_iff
    (mul_nonneg hα_nn (norm_nonneg _))).mpr fun p ↦ ?_⟩
  rw [WeightedSupFun.coe_sub, sum_smul_sspAsyncDrift_apply hProp k hπ_sum Q₁ lam p,
    sum_smul_sspAsyncDrift_apply hProp k hπ_sum Q₂ lam p]
  have hdiff : ((1 - π p) * Q₁ p + π p * sspQOp hProp k lam Q₁ p) -
      ((1 - π p) * Q₂ p + π p * sspQOp hProp k lam Q₂ p) =
      (1 - π p) * (Q₁ - Q₂) p + π p * (sspQOp hProp k lam Q₁ - sspQOp hProp k lam Q₂) p := by
    simp only [WeightedSupFun.coe_sub]; ring
  rw [hdiff]
  have h1π_nn : 0 ≤ 1 - π p := sub_nonneg.mpr (hπ_le_one p)
  have hπ_nn : 0 ≤ π p := (hπ_pos p).le
  have hQ_pt : |(Q₁ - Q₂) p| ≤ ‖Q₁ - Q₂‖ * sspQWeight hProp p :=
    WeightedSupFun.abs_apply_le_norm_mul (Q₁ - Q₂) p
  have hT_pt : |(sspQOp hProp k lam Q₁ - sspQOp hProp k lam Q₂) p| ≤
      (γ * ‖Q₁ - Q₂‖) * sspQWeight hProp p :=
    (WeightedSupFun.abs_apply_le_norm_mul (sspQOp hProp k lam Q₁ - sspQOp hProp k lam Q₂) p).trans
      (mul_le_mul_of_nonneg_right (norm_sspQOp_sub_le hProp k lam Q₁ Q₂)
        (zero_le_one.trans (one_le_sspQWeight hProp p)))
  have hπ_ge : π_min ≤ π p := Finset.inf'_le π (Finset.mem_univ p)
  have hmod : 1 - (1 - γ) * π p ≤ α_π := by dsimp only [α_π]; nlinarith
  calc |(1 - π p) * (Q₁ - Q₂) p + π p * (sspQOp hProp k lam Q₁ - sspQOp hProp k lam Q₂) p|
      ≤ |(1 - π p) * (Q₁ - Q₂) p| + |π p * (sspQOp hProp k lam Q₁ - sspQOp hProp k lam Q₂) p| :=
        abs_add_le _ _
    _ = (1 - π p) * |(Q₁ - Q₂) p| + π p * |(sspQOp hProp k lam Q₁ - sspQOp hProp k lam Q₂) p| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1π_nn, abs_of_nonneg hπ_nn]
    _ ≤ (1 - π p) * (‖Q₁ - Q₂‖ * sspQWeight hProp p) +
          π p * ((γ * ‖Q₁ - Q₂‖) * sspQWeight hProp p) :=
        add_le_add (mul_le_mul_of_nonneg_left hQ_pt h1π_nn)
          (mul_le_mul_of_nonneg_left hT_pt hπ_nn)
    _ = (1 - (1 - γ) * π p) * (‖Q₁ - Q₂‖ * sspQWeight hProp p) := by ring
    _ ≤ α_π * (‖Q₁ - Q₂‖ * sspQWeight hProp p) :=
        mul_le_mul_of_nonneg_right hmod
          (mul_nonneg (norm_nonneg _) (zero_le_one.trans (one_le_sspQWeight hProp p)))
    _ = α_π * ‖Q₁ - Q₂‖ * sspQWeight hProp p := by ring

/-- For any strictly positive probability distribution `π : S × U → ℝ`, `sspQStar hProp k lam` is
the **unique** fixed point of `Q ↦ ∑_y π(y) • sspAsyncDrift hProp k Q y lam`. -/
theorem sum_smul_sspAsyncDrift_eq_self_iff {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ)
    {π : S × U → ℝ} (hπ_pos : ∀ p, 0 < π p) (hπ_sum : ∑ p : S × U, π p = 1)
    (lam : ℝ) (Q : WeightedSupFun (S × U) (sspQWeight hProp)) :
    (∑ y : S × U, π y • sspAsyncDrift hProp k Q y lam) = Q ↔ Q = sspQStar hProp k lam := by
  constructor
  · intro hfp
    refine eq_sspQStar_of_fixedPt hProp k lam ?_
    ext p
    have hp := congrArg (fun W : WeightedSupFun (S × U) (sspQWeight hProp) ↦ W p) hfp
    rw [sum_smul_sspAsyncDrift_apply hProp k hπ_sum Q lam p] at hp
    have hmul : π p * (sspQOp hProp k lam Q p - Q p) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hπ_pos p).ne')
  · rintro rfl
    exact sum_smul_sspAsyncDrift_sspQStar hProp k hπ_sum lam

/-- Coordinatewise Lipschitz continuity of `Q ↦ sspAsyncDrift hProp k Q y lam p` and norm
Lipschitz continuity of `λ ↦ sspAsyncDrift hProp k Q y λ`. -/
theorem sspAsyncDrift_lipschitz {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ)
    (Q₁ Q₂ : WeightedSupFun (S × U) (sspQWeight hProp)) (y : S × U) (lam₁ lam₂ : ℝ)
    (p : S × U) :
    |sspAsyncDrift hProp k Q₁ y lam₁ p - sspAsyncDrift hProp k Q₂ y lam₁ p| ≤
        sspQWeight hProp p * ‖Q₁ - Q₂‖ ∧
      ‖sspAsyncDrift hProp k Q₁ y lam₁ - sspAsyncDrift hProp k Q₁ y lam₂‖ ≤ |lam₁ - lam₂| := by
  constructor
  · rw [sspAsyncDrift_apply, sspAsyncDrift_apply]
    split_ifs
    · have hw_nn : 0 ≤ sspQWeight hProp p := zero_le_one.trans (one_le_sspQWeight hProp p)
      have hle : sspContractionFactor hProp * ‖Q₁ - Q₂‖ ≤ ‖Q₁ - Q₂‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (sspContractionFactor_lt_one hProp).le
      calc |sspQOp hProp k lam₁ Q₁ p - sspQOp hProp k lam₁ Q₂ p|
          ≤ ‖sspQOp hProp k lam₁ Q₁ - sspQOp hProp k lam₁ Q₂‖ * sspQWeight hProp p :=
            WeightedSupFun.abs_apply_le_norm_mul (sspQOp hProp k lam₁ Q₁ - sspQOp hProp k lam₁ Q₂) p
        _ ≤ (sspContractionFactor hProp * ‖Q₁ - Q₂‖) * sspQWeight hProp p :=
            mul_le_mul_of_nonneg_right (norm_sspQOp_sub_le hProp k lam₁ Q₁ Q₂) hw_nn
        _ ≤ ‖Q₁ - Q₂‖ * sspQWeight hProp p := mul_le_mul_of_nonneg_right hle hw_nn
        _ = sspQWeight hProp p * ‖Q₁ - Q₂‖ := mul_comm _ _
    · simpa only [WeightedSupFun.coe_sub, mul_comm] using
        WeightedSupFun.abs_apply_le_norm_mul (Q₁ - Q₂) p
  · refine (WeightedSupFun.norm_le_iff (abs_nonneg _)).mpr fun q ↦ ?_
    rw [WeightedSupFun.coe_sub, sspAsyncDrift_apply, sspAsyncDrift_apply]
    have hw1 : 1 ≤ sspQWeight hProp q := one_le_sspQWeight hProp q
    split_ifs
    · rw [sspQOp_apply, sspQOp_apply]
      have hsub : (k q.1 q.2 + (∑ j ∈ Finset.univ.erase i₀,
            P q.1 q.2 j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₁ (j, v))) - lam₁) -
          (k q.1 q.2 + (∑ j ∈ Finset.univ.erase i₀,
            P q.1 q.2 j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q₁ (j, v))) - lam₂) =
          -(lam₁ - lam₂) := by ring
      rw [hsub, abs_neg]
      exact le_mul_of_one_le_right (abs_nonneg _) hw1
    · rw [sub_self, abs_zero]
      exact mul_nonneg (abs_nonneg _) (zero_le_one.trans hw1)

/-- Asynchronous SSP Q-learning martingale difference term `M_{n+1}^{i, u}(Q)`
(`main.tex`, line 145). -/
noncomputable def sspAsyncMDS (P : S → U → S → ℝ) (i₀ : S) (Q : S × U → ℝ)
    (X_cur : S) (Z_cur : U) (X_next : S) (p : S × U) : ℝ :=
  if (X_cur, Z_cur) = p then
    (if X_next ≠ i₀ then Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (X_next, v)) else 0) -
      ∑ j ∈ Finset.univ.erase i₀,
        P p.1 p.2 j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (j, v))
  else 0

lemma sspAsyncMDS_def (P : S → U → S → ℝ) (i₀ : S) (Q : S × U → ℝ)
    (X_cur : S) (Z_cur : U) (X_next : S) (p : S × U) :
    sspAsyncMDS P i₀ Q X_cur Z_cur X_next p =
      if (X_cur, Z_cur) = p then
        (if X_next ≠ i₀ then
          Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (X_next, v)) else 0) -
          ∑ j ∈ Finset.univ.erase i₀,
            P p.1 p.2 j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (j, v))
      else 0 := by
  rfl

/-- Algebraic equivalence between the asynchronous SSP Q-learning step (3a) (`main.tex`,
lines 129–130) and the stochastic approximation decomposition (4a) (`main.tex`, line 137) built
from `sspAsyncDrift` and `sspAsyncMDS`. -/
theorem sspAsync_step_eq {P : S → U → S → ℝ} {i₀ : S}
    (hProp : IsProperUnichainMDP P i₀) (k : S → U → ℝ)
    (Q : WeightedSupFun (S × U) (sspQWeight hProp))
    (X_cur : S) (Z_cur : U) (X_next : S) (lam a_step : ℝ) (p : S × U) :
    Q p + a_step *
        (sspAsyncDrift hProp k Q (X_cur, Z_cur) lam p - Q p +
          sspAsyncMDS P i₀ Q X_cur Z_cur X_next p) =
      Q p + a_step *
        if (X_cur, Z_cur) = p then
          k p.1 p.2 +
            (if X_next ≠ i₀ then
              Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (X_next, v)) else 0) -
            lam - Q p
        else 0 := by
  rw [sspAsyncDrift_apply, sspAsyncMDS_def]
  by_cases hyp : (X_cur, Z_cur) = p
  · simp only [hyp, ↓reduceIte, sspQOp_apply]; ring
  · simp only [hyp, ↓reduceIte]; ring

/-- **Martingale difference conditional-mean zero identity (`main.tex`, lines 145, 175):**
for every `(X_cur, Z_cur)` and `p : S × U`, the one-step conditional expectation of `sspAsyncMDS`
under `P X_cur Z_cur` vanishes. -/
theorem sum_mul_sspAsyncMDS_eq_zero {P : S → U → S → ℝ} (hP : IsMDPTransitionKernel P)
    (i₀ : S) (Q : S × U → ℝ) (X_cur : S) (Z_cur : U) (p : S × U) :
    ∑ x_next : S, P X_cur Z_cur x_next * sspAsyncMDS P i₀ Q X_cur Z_cur x_next p = 0 := by
  by_cases hyp : (X_cur, Z_cur) = p
  · rcases p with ⟨i, u⟩
    rcases Prod.mk.inj hyp with ⟨rfl, rfl⟩
    simp_rw [sspAsyncMDS_def, ite_true, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hP.sum_eq_one X_cur Z_cur, one_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
    have herase : ∑ x ∈ Finset.univ.erase i₀, P X_cur Z_cur x *
        (if x ≠ i₀ then Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (x, v)) else 0) =
        ∑ x ∈ Finset.univ.erase i₀, P X_cur Z_cur x *
          Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (x, v)) :=
      Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
    rw [herase, sub_self]
  · simp [sspAsyncMDS_def, hyp]

end SSPAsyncQLearning

/-! ### 3. Relative Value Iteration (RVI) Q-Learning -/

section RVIQOp

variable {S U : Type*} [Fintype S] [Fintype U] [Nonempty U]

/-- Synchronous RVI Q-learning operator (`\label{RVI}`, `main.tex`, lines 450–452):
`(rviQOp P k i₀ u₀ Q)(i, u) = k(i, u) + ∑_j P(i, u, j) min_v Q(j, v) - Q(i₀, u₀)`. -/
noncomputable def rviQOp (P : S → U → S → ℝ) (k : S → U → ℝ) (i₀ : S) (u₀ : U)
    (Q : S × U → ℝ) (p : S × U) : ℝ :=
  k p.1 p.2 +
    (∑ j : S, P p.1 p.2 j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (j, v))) -
    Q (i₀, u₀)

lemma rviQOp_def (P : S → U → S → ℝ) (k : S → U → ℝ) (i₀ : S) (u₀ : U)
    (Q : S × U → ℝ) (p : S × U) :
    rviQOp P k i₀ u₀ Q p =
      k p.1 p.2 +
        (∑ j : S, P p.1 p.2 j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (j, v))) -
        Q (i₀, u₀) := by
  rfl

@[simp, grind =]
lemma rviQOp_apply (P : S → U → S → ℝ) (k : S → U → ℝ) (i₀ : S) (u₀ : U)
    (Q : S × U → ℝ) (p : S × U) :
    rviQOp P k i₀ u₀ Q p =
      k p.1 p.2 +
        (∑ j : S, P p.1 p.2 j * Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (j, v))) -
        Q (i₀, u₀) := by
  rfl

/-- Fixed points of `rviQOp P k i₀ u₀` are precisely solutions `Q` of `IsAvgQFactorSol` with scalar
gain `Q(i₀, u₀)`. -/
theorem rviQOp_fixedPoint_iff_isAvgQFactorSol (P : S → U → S → ℝ) (k : S → U → ℝ)
    (i₀ : S) (u₀ : U) (Q : S × U → ℝ) :
    rviQOp P k i₀ u₀ Q = Q ↔ IsAvgQFactorSol P k (Q (i₀, u₀)) Q := by
  rw [funext_iff, isAvgQFactorSol_iff]
  exact ⟨fun h i u ↦ (h (i, u)).symm, fun h ⟨i, u⟩ ↦ (h i u).symm⟩

/-- On any unichain MDP, every fixed point `Q` of `rviQOp P k i₀ u₀` satisfies
`Q(i₀, u₀) = optimalAverageCost hU k` (`main.tex`, lines 453, 463). -/
theorem eq_optimalAverageCost_of_rviQOp_fixedPoint [DecidableEq S] {P : S → U → S → ℝ}
    (hU : IsUnichainMDP P) {k : S → U → ℝ} {i₀ : S} {u₀ : U} {Q : S × U → ℝ}
    (hQ : rviQOp P k i₀ u₀ Q = Q) :
    Q (i₀, u₀) = optimalAverageCost hU k :=
  eq_optimalAverageCost_of_isAvgQFactorSol hU
    ((rviQOp_fixedPoint_iff_isAvgQFactorSol P k i₀ u₀ Q).mp hQ)

/-- Existence of a fixed point of `rviQOp P k i₀ u₀` on any finite unichain MDP. -/
theorem exists_rviQOp_fixedPoint [DecidableEq S] {P : S → U → S → ℝ}
    (hU : IsUnichainMDP P) (k : S → U → ℝ) (i₀ : S) (u₀ : U) :
    ∃ Q : S × U → ℝ, rviQOp P k i₀ u₀ Q = Q ∧ Q (i₀, u₀) = optimalAverageCost hU k := by
  let β := optimalAverageCost hU k
  let V₀ := optimalAverageBias hU k
  let c := k i₀ u₀ + (∑ j : S, P i₀ u₀ j * V₀ j) - 2 * β
  let V : S → ℝ := fun j ↦ V₀ j - c
  have hV : IsAvgBellmanSol P k β V := by
    rw [isAvgBellmanSol_iff]
    intro i
    have hV₀ := (isAvgBellmanSol_iff P k β V₀).mp (isAvgBellmanSol_optimalAverageCost hU k) i
    have hshift : ∀ u : U, k i u + ∑ j : S, P i u j * V j =
        (k i u + ∑ j : S, P i u j * V₀ j) - c := fun u ↦ by
      dsimp only [V]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hU.isMDPTransitionKernel.sum_eq_one i u, one_mul]
      ring
    simp_rw [hshift]
    rw [inf'_sub_const, ← hV₀]
    dsimp only [V]; ring
  let Q : S × U → ℝ := fun p ↦ k p.1 p.2 + (∑ j : S, P p.1 p.2 j * V j) - β
  have hQ_sol : IsAvgQFactorSol P k β Q := (isAvgQFactorSol_of_isAvgBellmanSol hV).1
  have hQi₀ : Q (i₀, u₀) = β := by
    dsimp only [Q, V, c]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hU.isMDPTransitionKernel.sum_eq_one i₀ u₀, one_mul]
    ring
  exact ⟨Q, (rviQOp_fixedPoint_iff_isAvgQFactorSol P k i₀ u₀ Q).mpr (hQi₀.symm ▸ hQ_sol), hQi₀⟩

end RVIQOp

section RVIAsync

variable {S U : Type*} [DecidableEq S] [Fintype U] [DecidableEq U] [Nonempty U]

/-- One-step asynchronous RVI Q-learning update (`\label{a_stoc_RVI}`, `main.tex`, lines 460–462):
updates coordinate `p = (X_cur, Z_cur)` toward
`k(i, u) + min_v Q(X_next, v) - Q(i₀, u₀)` with step size `a_step`. -/
noncomputable def rviAsyncUpdate (k : S → U → ℝ) (i₀ : S) (u₀ : U) (a_step : ℝ)
    (Q : S × U → ℝ) (X_cur : S) (Z_cur : U) (X_next : S) (p : S × U) : ℝ :=
  Q p + a_step *
    if (X_cur, Z_cur) = p then
      k p.1 p.2 + Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (X_next, v)) -
        Q (i₀, u₀) - Q p
    else 0

lemma rviAsyncUpdate_def (k : S → U → ℝ) (i₀ : S) (u₀ : U) (a_step : ℝ)
    (Q : S × U → ℝ) (X_cur : S) (Z_cur : U) (X_next : S) (p : S × U) :
    rviAsyncUpdate k i₀ u₀ a_step Q X_cur Z_cur X_next p =
      Q p + a_step *
        if (X_cur, Z_cur) = p then
          k p.1 p.2 + Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (X_next, v)) -
            Q (i₀, u₀) - Q p
        else 0 := by
  rfl

/-- Conditional expectation of `rviAsyncUpdate` over `X_next ~ P(X_cur, Z_cur, ·)` recovers the
asynchronous step driven by `rviQOp`. -/
theorem sum_mul_rviAsyncUpdate_eq [Fintype S] {P : S → U → S → ℝ}
    (hP : IsMDPTransitionKernel P) (k : S → U → ℝ) (i₀ : S) (u₀ : U) (a_step : ℝ)
    (Q : S × U → ℝ) (X_cur : S) (Z_cur : U) (p : S × U) :
    ∑ x_next : S, P X_cur Z_cur x_next *
        rviAsyncUpdate k i₀ u₀ a_step Q X_cur Z_cur x_next p =
      Q p + a_step * if (X_cur, Z_cur) = p then rviQOp P k i₀ u₀ Q p - Q p else 0 := by
  by_cases hyp : (X_cur, Z_cur) = p
  · rcases p with ⟨i, u⟩
    rcases Prod.mk.inj hyp with ⟨rfl, rfl⟩
    simp_rw [rviAsyncUpdate_def, ite_true, rviQOp_apply]
    have hrew : ∀ x_next : S,
        P X_cur Z_cur x_next *
          (Q (X_cur, Z_cur) + a_step *
            (k X_cur Z_cur + Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (x_next, v)) -
              Q (i₀, u₀) - Q (X_cur, Z_cur))) =
        P X_cur Z_cur x_next *
          (Q (X_cur, Z_cur) + a_step * (k X_cur Z_cur - Q (i₀, u₀) - Q (X_cur, Z_cur))) +
          a_step * (P X_cur Z_cur x_next *
            Finset.univ.inf' Finset.univ_nonempty (fun v ↦ Q (x_next, v))) :=
      fun _ ↦ by ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hP.sum_eq_one X_cur Z_cur,
      one_mul, ← Finset.mul_sum]
    ring
  · simp only [rviAsyncUpdate_def, hyp, ↓reduceIte, mul_zero, add_zero, ← Finset.sum_mul,
      hP.sum_eq_one X_cur Z_cur, one_mul]

end RVIAsync

end Papers.arxiv_2206_03328
