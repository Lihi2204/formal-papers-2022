module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Lessard, "The Analysis of
   Optimization Algorithms, A Dissipativity Approach", arXiv:2205.14264 (v1),
   https://arxiv.org/abs/2205.14264, DOI: https://doi.org/10.1109/MCS.2022.3157115. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.KroneckerProduct
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Dissipativity Theory, Geometric Convergence Rates, and LTI Feedback Systems

Formalization of the foundational dissipativity framework for analyzing iterative optimization
algorithms from Laurent Lessard, *The Analysis of Optimization Algorithms, A Dissipativity
Approach* (`arXiv:2205.14264v1`, Sections 1, 2, 3, 5, and 9):

- **Geometric and worst-case convergence rates**: `HasGeometricRate`, `worstCaseGeomRateSet`,
  `worstCaseGeomRate`, and `hasGeometricRate_of_gt_worstCaseGeomRate`, certifying uniform
  geometric convergence for every rate strictly above the worst-case infimum.
- **Dissipation inequalities and Lyapunov certificates**: `dissipation_sublinear_function_rate`
  and `dissipation_sublinear_avg_rate` for `O(1 / (k + 1))` function-value decrease,
  `dissipation_geometric_lyapunov` for nonpositive supply rates, and
  `dissipation_potential_lyapunov` for potential-augmented storage functions `V + ψ`.
- **General multi-oracle LTI feedback interconnection**: `LTIFeedbackSystem`,
  `IsLTIFeedbackTrajectory`, `IsLTIFeedbackEquilibrium`, and the equilibrium-shift theorem
  `isLTIFeedbackTrajectory_sub_equilibrium` on arbitrary real vector spaces.
- **Dimension-independent Kronecker scalability**: equivalence between finite matrix LMIs
  `(-M).PosSemidef` and Hilbert-space Kronecker quadratic dissipation inequalities
  `MonotoneOperator.kroneckerQuadForm M v ≤ 0` (`kroneckerQuadForm_nonpos_iff_neg_posSemidef`),
  conic S-procedure supply relaxations, and quadratic storage coercivity from `P.PosDef`.

## Main declarations

- `Papers.arxiv_2205_14264.HasGeometricRate`,
  `Papers.arxiv_2205_14264.worstCaseGeomRate`,
  `Papers.arxiv_2205_14264.hasGeometricRate_of_gt_worstCaseGeomRate`
- `Papers.arxiv_2205_14264.dissipation_sublinear_function_rate`,
  `Papers.arxiv_2205_14264.dissipation_geometric_lyapunov`,
  `Papers.arxiv_2205_14264.dissipation_potential_lyapunov`
- `Papers.arxiv_2205_14264.LTIFeedbackSystem`,
  `Papers.arxiv_2205_14264.IsLTIFeedbackTrajectory`,
  `Papers.arxiv_2205_14264.IsLTIFeedbackEquilibrium`,
  `Papers.arxiv_2205_14264.isLTIFeedbackTrajectory_sub_equilibrium`
- `Papers.arxiv_2205_14264.kroneckerQuadForm_nonpos_of_neg_posSemidef`,
  `Papers.arxiv_2205_14264.neg_posSemidef_of_kroneckerQuadForm_nonpos`,
  `Papers.arxiv_2205_14264.kroneckerQuadForm_nonpos_iff_neg_posSemidef`,
  `Papers.arxiv_2205_14264.hasGeometricRate_of_quadStorage_dissipation`

## Source correspondence

Anchored to `main.tex` (`arXiv:2205.14264v1`):

- `\label{def:gemoconv}` (Section 1): `HasGeometricRate`, `HasGeometricRate.mono`,
  `hasGeometricRate_of_step_contraction`.
- `\label{def:conv_rate}` (Section 1): `worstCaseGeomRateSet`, `worstCaseGeomRate`,
  `worstCaseGeomRate_le`, `hasGeometricRate_of_gt_worstCaseGeomRate`.
- `\label{eq:genalg}`, `\label{eq:gendyn}` (Sections 2.4 & 9): `LTIFeedbackSystem`,
  `LTIFeedbackSystem.blockMatrix`, `IsLTIFeedbackTrajectory`,
  `isLTIFeedbackTrajectory_iff_blockMatrix`, `IsLTIFeedbackEquilibrium`,
  `isLTIFeedbackTrajectory_sub_equilibrium`.
- `\label{eq:diss_will}`, `\label{eq:diss_basic}` (Sections 3 & 5):
  `dissipation_sublinear_avg_rate`, `dissipation_sublinear_function_rate`,
  `storage_le_pow_mul_of_dissipation`, `dissipation_geometric_lyapunov`,
  `dissipation_potential_lyapunov`.
- `\label{sec:scalability}` (Section 9.1): `kroneckerQuadForm_nonpos_of_neg_posSemidef`,
  `neg_posSemidef_of_kroneckerQuadForm_nonpos`, `kroneckerQuadForm_nonpos_iff_neg_posSemidef`,
  `kroneckerQuadForm_le_of_lmi`, `kroneckerQuadForm_le_sum_smul_of_lmi`,
  `exists_pos_mul_sum_norm_sq_le_quadStorage_of_posDef`,
  `exists_pos_mul_quadStorage_le_sum_norm_sq`, `hasGeometricRate_of_quadStorage_dissipation`.
-/

@[expose] public section

open Filter Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2205_14264

/-! ### Geometric and Worst-Case Convergence Rates -/

section GeometricRate

variable {ι H : Type*} [NormedAddCommGroup H]

/-- Geometric convergence of a sequence `x : ℕ → H` to `xStar : H` with rate parameter `ρ : ℝ`:
there exists `K > 0` such that `‖x k - xStar‖ ≤ K * ρ ^ k * ‖x 0 - xStar‖` for every `k : ℕ`. -/
def HasGeometricRate (ρ : ℝ) (x : ℕ → H) (xStar : H) : Prop :=
  ∃ K > 0, ∀ k : ℕ, ‖x k - xStar‖ ≤ K * ρ ^ k * ‖x 0 - xStar‖

/-- Definitional unfolding of `HasGeometricRate`. -/
theorem hasGeometricRate_def (ρ : ℝ) (x : ℕ → H) (xStar : H) :
    HasGeometricRate ρ x xStar ↔ ∃ K > 0, ∀ k : ℕ, ‖x k - xStar‖ ≤ K * ρ ^ k * ‖x 0 - xStar‖ :=
  Iff.rfl

/-- Monotonicity of `HasGeometricRate` in the nonnegative rate parameter `ρ`. -/
theorem HasGeometricRate.mono {ρ₁ ρ₂ : ℝ} {x : ℕ → H} {xStar : H}
    (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (h : HasGeometricRate ρ₁ x xStar) :
    HasGeometricRate ρ₂ x xStar := by
  obtain ⟨K, hK, hbound⟩ := h
  refine ⟨K, hK, fun k ↦ (hbound k).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁ hρ₁₂ k) hK.le) (norm_nonneg _)

/-- A per-step contraction `‖x (k + 1) - xStar‖ ≤ ρ * ‖x k - xStar‖` with `0 ≤ ρ` certifies
`HasGeometricRate ρ x xStar` with constant `K = 1`. -/
theorem hasGeometricRate_of_step_contraction {ρ : ℝ} {x : ℕ → H} {xStar : H}
    (hρ : 0 ≤ ρ) (hstep : ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ ρ * ‖x k - xStar‖) :
    HasGeometricRate ρ x xStar := by
  refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
  rw [one_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖x (k + 1) - xStar‖ ≤ ρ * ‖x k - xStar‖ := hstep k
      _ ≤ ρ * (ρ ^ k * ‖x 0 - xStar‖) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (k + 1) * ‖x 0 - xStar‖ := by rw [pow_succ', mul_assoc]

/-- The set of positive rate parameters `ρ` admitting a uniform constant `K > 0` such that
`‖traj inst x₀ k - star inst‖ ≤ K * ρ ^ k * ‖traj inst x₀ 0 - star inst‖` across all instances
`inst ∈ F`, all initial conditions `x₀ : H`, and all iterations `k : ℕ`. -/
def worstCaseGeomRateSet (F : Set ι) (traj : ι → H → ℕ → H) (star : ι → H) : Set ℝ :=
  {ρ : ℝ | 0 < ρ ∧ ∃ K > 0, ∀ inst ∈ F, ∀ x₀ : H, ∀ k : ℕ,
    ‖traj inst x₀ k - star inst‖ ≤ K * ρ ^ k * ‖traj inst x₀ 0 - star inst‖}

/-- Definitional unfolding of `worstCaseGeomRateSet`. -/
theorem worstCaseGeomRateSet_def (F : Set ι) (traj : ι → H → ℕ → H) (star : ι → H) :
    worstCaseGeomRateSet F traj star =
      {ρ : ℝ | 0 < ρ ∧ ∃ K > 0, ∀ inst ∈ F, ∀ x₀ : H, ∀ k : ℕ,
        ‖traj inst x₀ k - star inst‖ ≤ K * ρ ^ k * ‖traj inst x₀ 0 - star inst‖} :=
  rfl

/-- `worstCaseGeomRateSet` is bounded below by `0`. -/
theorem bddBelow_worstCaseGeomRateSet (F : Set ι) (traj : ι → H → ℕ → H) (star : ι → H) :
    BddBelow (worstCaseGeomRateSet F traj star) :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- The worst-case geometric convergence rate `ρ(A, F)` over an admissible family `F` of problem
instances, defined as the infimum of all uniformly valid geometric rate parameters `ρ > 0`. -/
noncomputable def worstCaseGeomRate (F : Set ι) (traj : ι → H → ℕ → H) (star : ι → H) : ℝ :=
  sInf (worstCaseGeomRateSet F traj star)

/-- Definitional unfolding of `worstCaseGeomRate`. -/
theorem worstCaseGeomRate_def (F : Set ι) (traj : ι → H → ℕ → H) (star : ι → H) :
    worstCaseGeomRate F traj star =
      sInf {ρ : ℝ | 0 < ρ ∧ ∃ K > 0, ∀ inst ∈ F, ∀ x₀ : H, ∀ k : ℕ,
        ‖traj inst x₀ k - star inst‖ ≤ K * ρ ^ k * ‖traj inst x₀ 0 - star inst‖} :=
  rfl

/-- The worst-case geometric convergence rate is nonnegative. -/
theorem worstCaseGeomRate_nonneg (F : Set ι) (traj : ι → H → ℕ → H) (star : ι → H) :
    0 ≤ worstCaseGeomRate F traj star :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- Any uniform geometric convergence bound with rate `ρ > 0` yields an upper bound
`worstCaseGeomRate F traj star ≤ ρ`. -/
theorem worstCaseGeomRate_le {F : Set ι} {traj : ι → H → ℕ → H} {star : ι → H} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hbound : ∃ K > 0, ∀ inst ∈ F, ∀ x₀ : H, ∀ k : ℕ,
      ‖traj inst x₀ k - star inst‖ ≤ K * ρ ^ k * ‖traj inst x₀ 0 - star inst‖) :
    worstCaseGeomRate F traj star ≤ ρ :=
  csInf_le (bddBelow_worstCaseGeomRateSet F traj star) ⟨hρ, hbound⟩

/-- Every rate `ρ` strictly greater than `worstCaseGeomRate F traj star` (when the feasible rate
set is nonempty) certifies uniform geometric convergence across all instances in `F` and all
initial conditions `x₀ : H`. -/
theorem hasGeometricRate_of_gt_worstCaseGeomRate {F : Set ι} {traj : ι → H → ℕ → H}
    {star : ι → H} (hne : (worstCaseGeomRateSet F traj star).Nonempty) {ρ : ℝ}
    (hρ : worstCaseGeomRate F traj star < ρ) :
    (∃ K > 0, ∀ inst ∈ F, ∀ x₀ : H, ∀ k : ℕ,
      ‖traj inst x₀ k - star inst‖ ≤ K * ρ ^ k * ‖traj inst x₀ 0 - star inst‖) ∧
    (∀ inst ∈ F, ∀ x₀ : H, HasGeometricRate ρ (traj inst x₀) (star inst)) := by
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_lt⟩ := exists_lt_of_csInf_lt hne hρ
  obtain ⟨hρ₀_pos, K, hK, hbound⟩ := hρ₀_mem
  have hunif : ∀ inst ∈ F, ∀ x₀ : H, ∀ k : ℕ,
      ‖traj inst x₀ k - star inst‖ ≤ K * ρ ^ k * ‖traj inst x₀ 0 - star inst‖ := by
    intro inst hinst x₀ k
    exact (hbound inst hinst x₀ k).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₀_pos.le hρ₀_lt.le k) hK.le)
        (norm_nonneg _))
  exact ⟨⟨K, hK, hunif⟩, fun inst hinst x₀ ↦ ⟨K, hK, hunif inst hinst x₀⟩⟩

end GeometricRate

/-! ### Dissipation Inequalities and Lyapunov Certificates -/

section Dissipation

/-- Telescoping sum bound for a standard dissipation inequality
`V (x (i + 1)) - V (x i) ≤ -(f (x i) - fStar)`: the cumulative function-value suboptimality
over `0, ..., k` is bounded by `V (x 0) - V (x (k + 1))`. -/
theorem sum_sub_le_of_dissipation {X : Type*} {V f : X → ℝ} {x : ℕ → X} {fStar : ℝ}
    (hdiss : ∀ i : ℕ, V (x (i + 1)) - V (x i) ≤ -(f (x i) - fStar)) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (f (x i) - fStar) ≤ V (x 0) - V (x (k + 1)) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one]
    linarith [hdiss 0]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [hdiss (k + 1)]

/-- Sublinear `O(1 / (k + 1))` ergodic (average-iterate) function-value bound from a standard
dissipation inequality `V (x (i + 1)) - V (x i) ≤ -(f (x i) - fStar)` with nonnegative storage
function `V`. -/
theorem dissipation_sublinear_avg_rate {X : Type*} {V f : X → ℝ} {x : ℕ → X} {fStar : ℝ}
    (hdiss : ∀ i : ℕ, V (x (i + 1)) - V (x i) ≤ -(f (x i) - fStar))
    (hV_nonneg : ∀ k : ℕ, 0 ≤ V (x k)) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), f (x i)) / ((k : ℝ) + 1) - fStar ≤
      V (x 0) / ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsum : ∑ i ∈ Finset.range (k + 1), (f (x i) - fStar) ≤ V (x 0) :=
    (sum_sub_le_of_dissipation hdiss k).trans (sub_le_self _ (hV_nonneg (k + 1)))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hsum
  rw [sub_le_iff_le_add, div_le_iff₀ hk_pos, add_mul, div_mul_cancel₀ _ hk_pos.ne']
  linarith

/-- Sublinear `O(1 / (k + 1))` last-iterate function-value convergence rate from a standard
dissipation inequality `V (x (i + 1)) - V (x i) ≤ -(f (x i) - fStar)` when the objective values
`f (x i)` are nonincreasing along the trajectory. -/
theorem dissipation_sublinear_function_rate {X : Type*} {V f : X → ℝ} {x : ℕ → X} {fStar : ℝ}
    (hdiss : ∀ i : ℕ, V (x (i + 1)) - V (x i) ≤ -(f (x i) - fStar))
    (hV_nonneg : ∀ k : ℕ, 0 ≤ V (x k))
    (hf_mono : ∀ ⦃i k : ℕ⦄, i ≤ k → f (x k) ≤ f (x i)) (k : ℕ) :
    f (x k) - fStar ≤ V (x 0) / ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlower : ((k : ℝ) + 1) * (f (x k) - fStar) ≤
      ∑ i ∈ Finset.range (k + 1), (f (x i) - fStar) := by
    have hcard : ((k : ℝ) + 1) * (f (x k) - fStar) =
        ∑ _i ∈ Finset.range (k + 1), (f (x k) - fStar) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [hcard]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    linarith [hf_mono hik]
  have hsum : ∑ i ∈ Finset.range (k + 1), (f (x i) - fStar) ≤ V (x 0) :=
    (sum_sub_le_of_dissipation hdiss k).trans (sub_le_self _ (hV_nonneg (k + 1)))
  rw [le_div_iff₀ hk_pos]
  linarith

/-- Geometric decay of the storage function `V (ξ k) ≤ q ^ k * V (ξ 0)` from the modified
dissipation inequality `V (ξ (k + 1)) - q * V (ξ k) ≤ S k` with nonpositive supply `S k ≤ 0` and
`0 ≤ q`. -/
theorem storage_le_pow_mul_of_dissipation {X : Type*} {V : X → ℝ} {ξ : ℕ → X} {S : ℕ → ℝ}
    {q : ℝ} (hq : 0 ≤ q) (hdiss : ∀ k : ℕ, V (ξ (k + 1)) - q * V (ξ k) ≤ S k)
    (hS : ∀ k : ℕ, S k ≤ 0) (k : ℕ) :
    V (ξ k) ≤ q ^ k * V (ξ 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : V (ξ (k + 1)) ≤ q * V (ξ k) := by linarith [hdiss k, hS k]
    calc
      V (ξ (k + 1)) ≤ q * V (ξ k) := hstep
      _ ≤ q * (q ^ k * V (ξ 0)) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (k + 1) * V (ξ 0) := by rw [pow_succ', mul_assoc]

/-- Quadratic Lyapunov certificate from a dissipation inequality with nonpositive supply:
if `V (ξ (k + 1)) - ρ ^ 2 * V (ξ k) ≤ S k` with `S k ≤ 0` and `V` satisfies the quadratic bounds
`c₁ * ‖ξ k - ξStar‖ ^ 2 ≤ V (ξ k)` and `V (ξ 0) ≤ c₂ * ‖ξ 0 - ξStar‖ ^ 2` (`0 < c₁, c₂`), then
`‖ξ k - ξStar‖ ≤ Real.sqrt (c₂ / c₁) * ρ ^ k * ‖ξ 0 - ξStar‖` and `HasGeometricRate ρ ξ ξStar`. -/
theorem dissipation_geometric_lyapunov {H : Type*} [NormedAddCommGroup H] {V : H → ℝ}
    {ξ : ℕ → H} {ξStar : H} {S : ℕ → ℝ} {ρ c₁ c₂ : ℝ}
    (hρ : 0 ≤ ρ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hdiss : ∀ k : ℕ, V (ξ (k + 1)) - ρ ^ 2 * V (ξ k) ≤ S k)
    (hS : ∀ k : ℕ, S k ≤ 0)
    (hlower : ∀ k : ℕ, c₁ * ‖ξ k - ξStar‖ ^ 2 ≤ V (ξ k))
    (hupper : V (ξ 0) ≤ c₂ * ‖ξ 0 - ξStar‖ ^ 2) :
    (∀ k : ℕ, ‖ξ k - ξStar‖ ≤ Real.sqrt (c₂ / c₁) * ρ ^ k * ‖ξ 0 - ξStar‖) ∧
      HasGeometricRate ρ ξ ξStar := by
  have hbound : ∀ k : ℕ, ‖ξ k - ξStar‖ ≤ Real.sqrt (c₂ / c₁) * ρ ^ k * ‖ξ 0 - ξStar‖ := by
    intro k
    have hV : V (ξ k) ≤ (ρ ^ 2) ^ k * V (ξ 0) :=
      storage_le_pow_mul_of_dissipation (sq_nonneg ρ) hdiss hS k
    have h1 : c₁ * ‖ξ k - ξStar‖ ^ 2 ≤ (ρ ^ 2) ^ k * (c₂ * ‖ξ 0 - ξStar‖ ^ 2) :=
      (hlower k).trans (hV.trans (mul_le_mul_of_nonneg_left hupper (pow_nonneg (sq_nonneg ρ) k)))
    have h2 : ‖ξ k - ξStar‖ ^ 2 ≤ (Real.sqrt (c₂ / c₁) * ρ ^ k * ‖ξ 0 - ξStar‖) ^ 2 := by
      have hdiv : ‖ξ k - ξStar‖ ^ 2 ≤ ((ρ ^ 2) ^ k * (c₂ * ‖ξ 0 - ξStar‖ ^ 2)) / c₁ :=
        (le_div_iff₀' hc₁).mpr h1
      have hpow : (ρ ^ 2) ^ k = (ρ ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      calc
        ‖ξ k - ξStar‖ ^ 2 ≤ ((ρ ^ 2) ^ k * (c₂ * ‖ξ 0 - ξStar‖ ^ 2)) / c₁ := hdiv
        _ = (c₂ / c₁) * (ρ ^ k) ^ 2 * ‖ξ 0 - ξStar‖ ^ 2 := by rw [hpow]; ring
        _ = (Real.sqrt (c₂ / c₁) * ρ ^ k * ‖ξ 0 - ξStar‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hc₂.le hc₁.le)]
    exact le_of_sq_le_sq h2 (by positivity)
  exact ⟨hbound, ⟨Real.sqrt (c₂ / c₁), Real.sqrt_pos.mpr (div_pos hc₂ hc₁), hbound⟩⟩

/-- Potential-augmented dissipation inequality: when `V (ξ (k + 1)) - q * V (ξ k) ≤ S k` and the
supply rate satisfies `S k ≤ q * ψ (ξ k) - ψ (ξ (k + 1))`, the combined potential `V + ψ`
decays geometrically as `V (ξ k) + ψ (ξ k) ≤ q ^ k * (V (ξ 0) + ψ (ξ 0))`. -/
theorem dissipation_potential_lyapunov {X : Type*} {V ψ : X → ℝ} {ξ : ℕ → X} {S : ℕ → ℝ}
    {q : ℝ} (hq : 0 ≤ q) (hdiss : ∀ k : ℕ, V (ξ (k + 1)) - q * V (ξ k) ≤ S k)
    (hS : ∀ k : ℕ, S k ≤ q * ψ (ξ k) - ψ (ξ (k + 1))) (k : ℕ) :
    V (ξ k) + ψ (ξ k) ≤ q ^ k * (V (ξ 0) + ψ (ξ 0)) := by
  refine storage_le_pow_mul_of_dissipation (V := fun x ↦ V x + ψ x)
    (S := fun j ↦ S j - (q * ψ (ξ j) - ψ (ξ (j + 1)))) hq (fun j ↦ ?_) (fun j ↦ ?_) k
  · linarith [hdiss j]
  · linarith [hS j]

/-- Geometric convergence from a potential-augmented dissipation inequality when `V + ψ` satisfies
upper and lower quadratic norm bounds around `ξStar`. -/
theorem hasGeometricRate_of_potential_dissipation {H : Type*} [NormedAddCommGroup H]
    {V ψ : H → ℝ} {ξ : ℕ → H} {ξStar : H} {S : ℕ → ℝ} {ρ c₁ c₂ : ℝ}
    (hρ : 0 ≤ ρ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hdiss : ∀ k : ℕ, V (ξ (k + 1)) - ρ ^ 2 * V (ξ k) ≤ S k)
    (hS : ∀ k : ℕ, S k ≤ ρ ^ 2 * ψ (ξ k) - ψ (ξ (k + 1)))
    (hlower : ∀ k : ℕ, c₁ * ‖ξ k - ξStar‖ ^ 2 ≤ V (ξ k) + ψ (ξ k))
    (hupper : V (ξ 0) + ψ (ξ 0) ≤ c₂ * ‖ξ 0 - ξStar‖ ^ 2) :
    (∀ k : ℕ, ‖ξ k - ξStar‖ ≤ Real.sqrt (c₂ / c₁) * ρ ^ k * ‖ξ 0 - ξStar‖) ∧
      HasGeometricRate ρ ξ ξStar :=
  dissipation_geometric_lyapunov (V := fun x ↦ V x + ψ x)
    (S := fun j ↦ S j - (ρ ^ 2 * ψ (ξ j) - ψ (ξ (j + 1))))
    hρ hc₁ hc₂ (fun j ↦ by linarith [hdiss j]) (fun j ↦ by linarith [hS j]) hlower hupper

end Dissipation

/-! ### General Multi-Oracle LTI Feedback Interconnection -/

section LTIFeedback

/-- Discrete-time linear time-invariant (LTI) algorithm dynamics with `n` state channels and `m`
oracle channels, specified by real block matrices `(A, B, C, D)`. -/
@[ext]
structure LTIFeedbackSystem (n m : ℕ) where
  /-- State transition matrix `A ∈ ℝ^{n × n}`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Oracle-output-to-state matrix `B ∈ ℝ^{n × m}`. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- State-to-oracle-input matrix `C ∈ ℝ^{m × n}`. -/
  C : Matrix (Fin m) (Fin n) ℝ
  /-- Direct feedthrough matrix `D ∈ ℝ^{m × m}`. -/
  D : Matrix (Fin m) (Fin m) ℝ

/-- Stacked block transfer matrix `[[A, B], [C, D]]` of an `LTIFeedbackSystem n m`. -/
def LTIFeedbackSystem.blockMatrix {n m : ℕ} (sys : LTIFeedbackSystem n m) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks sys.A sys.B sys.C sys.D

/-- Definitional unfolding of `LTIFeedbackSystem.blockMatrix`. -/
theorem LTIFeedbackSystem.blockMatrix_def {n m : ℕ} (sys : LTIFeedbackSystem n m) :
    sys.blockMatrix = Matrix.fromBlocks sys.A sys.B sys.C sys.D :=
  rfl

/-- Evaluation of the Kronecker action of `sys.blockMatrix` on a stacked state-input pair
`Sum.elim ξ u`. -/
@[simp]
theorem LTIFeedbackSystem.kroneckerAct_blockMatrix {n m : ℕ} {H : Type*}
    [AddCommMonoid H] [Module ℝ H] (sys : LTIFeedbackSystem n m)
    (ξ : Fin n → H) (u : Fin m → H) :
    MonotoneOperator.kroneckerAct sys.blockMatrix (Sum.elim ξ u) =
      Sum.elim
        (MonotoneOperator.kroneckerAct sys.A ξ + MonotoneOperator.kroneckerAct sys.B u)
        (MonotoneOperator.kroneckerAct sys.C ξ + MonotoneOperator.kroneckerAct sys.D u) := by
  ext (i | j) <;>
    simp [LTIFeedbackSystem.blockMatrix_def, MonotoneOperator.kroneckerAct_apply,
      Fintype.sum_sum_type]

/-- Trajectory predicate for the discrete-time LTI system `sys` in feedback with a tuple of
(possibly set-valued) oracles `Φ : Fin m → H → Set H` on an arbitrary real module `H`:
`ξ (k + 1) = (A ⊗ Id_H) ξ k + (B ⊗ Id_H) u k`, `y k = (C ⊗ Id_H) ξ k + (D ⊗ Id_H) u k`, and
`u k i ∈ Φ i (y k i)` for all `k` and `i`. -/
def IsLTIFeedbackTrajectory {n m : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (sys : LTIFeedbackSystem n m) (Φ : Fin m → H → Set H)
    (ξ : ℕ → Fin n → H) (y u : ℕ → Fin m → H) : Prop :=
  (∀ k : ℕ, ξ (k + 1) = MonotoneOperator.kroneckerAct sys.A (ξ k) +
    MonotoneOperator.kroneckerAct sys.B (u k)) ∧
  (∀ k : ℕ, y k = MonotoneOperator.kroneckerAct sys.C (ξ k) +
    MonotoneOperator.kroneckerAct sys.D (u k)) ∧
  (∀ (k : ℕ) (i : Fin m), u k i ∈ Φ i (y k i))

/-- Definitional unfolding of `IsLTIFeedbackTrajectory`. -/
theorem isLTIFeedbackTrajectory_def {n m : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (sys : LTIFeedbackSystem n m) (Φ : Fin m → H → Set H)
    (ξ : ℕ → Fin n → H) (y u : ℕ → Fin m → H) :
    IsLTIFeedbackTrajectory sys Φ ξ y u ↔
      (∀ k : ℕ, ξ (k + 1) = MonotoneOperator.kroneckerAct sys.A (ξ k) +
        MonotoneOperator.kroneckerAct sys.B (u k)) ∧
      (∀ k : ℕ, y k = MonotoneOperator.kroneckerAct sys.C (ξ k) +
        MonotoneOperator.kroneckerAct sys.D (u k)) ∧
      (∀ (k : ℕ) (i : Fin m), u k i ∈ Φ i (y k i)) :=
  Iff.rfl

/-- Equivalent block-matrix characterization of `IsLTIFeedbackTrajectory` using
`sys.blockMatrix`. -/
theorem isLTIFeedbackTrajectory_iff_blockMatrix {n m : ℕ} {H : Type*}
    [AddCommMonoid H] [Module ℝ H] (sys : LTIFeedbackSystem n m) (Φ : Fin m → H → Set H)
    (ξ : ℕ → Fin n → H) (y u : ℕ → Fin m → H) :
    IsLTIFeedbackTrajectory sys Φ ξ y u ↔
      (∀ k : ℕ, Sum.elim (ξ (k + 1)) (y k) =
        MonotoneOperator.kroneckerAct sys.blockMatrix (Sum.elim (ξ k) (u k))) ∧
      (∀ (k : ℕ) (i : Fin m), u k i ∈ Φ i (y k i)) := by
  rw [isLTIFeedbackTrajectory_def]
  constructor
  · rintro ⟨hξ, hy, hΦ⟩
    refine ⟨fun k ↦ ?_, hΦ⟩
    rw [sys.kroneckerAct_blockMatrix, hξ k, hy k]
  · rintro ⟨hblk, hΦ⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, hΦ⟩
    · have hk := hblk k
      rw [sys.kroneckerAct_blockMatrix] at hk
      funext i
      simpa using congr_fun hk (Sum.inl i)
    · have hk := hblk k
      rw [sys.kroneckerAct_blockMatrix] at hk
      funext j
      simpa using congr_fun hk (Sum.inr j)

/-- Stationary equilibrium `(ξStar, yStar, uStar)` of the LTI feedback interconnection
`(sys, Φ)`: `ξStar = (A ⊗ Id_H) ξStar + (B ⊗ Id_H) uStar`,
`yStar = (C ⊗ Id_H) ξStar + (D ⊗ Id_H) uStar`, and `uStar i ∈ Φ i (yStar i)`. -/
def IsLTIFeedbackEquilibrium {n m : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (sys : LTIFeedbackSystem n m) (Φ : Fin m → H → Set H)
    (ξStar : Fin n → H) (yStar uStar : Fin m → H) : Prop :=
  ξStar = MonotoneOperator.kroneckerAct sys.A ξStar +
    MonotoneOperator.kroneckerAct sys.B uStar ∧
  yStar = MonotoneOperator.kroneckerAct sys.C ξStar +
    MonotoneOperator.kroneckerAct sys.D uStar ∧
  ∀ i : Fin m, uStar i ∈ Φ i (yStar i)

/-- Definitional unfolding of `IsLTIFeedbackEquilibrium`. -/
theorem isLTIFeedbackEquilibrium_def {n m : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (sys : LTIFeedbackSystem n m) (Φ : Fin m → H → Set H)
    (ξStar : Fin n → H) (yStar uStar : Fin m → H) :
    IsLTIFeedbackEquilibrium sys Φ ξStar yStar uStar ↔
      ξStar = MonotoneOperator.kroneckerAct sys.A ξStar +
        MonotoneOperator.kroneckerAct sys.B uStar ∧
      yStar = MonotoneOperator.kroneckerAct sys.C ξStar +
        MonotoneOperator.kroneckerAct sys.D uStar ∧
      ∀ i : Fin m, uStar i ∈ Φ i (yStar i) :=
  Iff.rfl

/-- An equilibrium `(ξStar, yStar, uStar)` defines a constant trajectory of `(sys, Φ)`. -/
theorem IsLTIFeedbackEquilibrium.const_trajectory {n m : ℕ} {H : Type*}
    [AddCommMonoid H] [Module ℝ H] {sys : LTIFeedbackSystem n m} {Φ : Fin m → H → Set H}
    {ξStar : Fin n → H} {yStar uStar : Fin m → H}
    (heq : IsLTIFeedbackEquilibrium sys Φ ξStar yStar uStar) :
    IsLTIFeedbackTrajectory sys Φ (fun _ ↦ ξStar) (fun _ ↦ yStar) (fun _ ↦ uStar) :=
  ⟨fun _ ↦ heq.1, fun _ ↦ heq.2.1, fun _ ↦ heq.2.2⟩

/-- Coordinate shift of a set-valued oracle tuple `Φ` around a reference pair `(yStar, uStar)`:
`Δu ∈ shiftedOracle Φ yStar uStar i Δy ↔ uStar i + Δu ∈ Φ i (yStar i + Δy)`. -/
def shiftedOracle {m : ℕ} {H : Type*} [Add H] (Φ : Fin m → H → Set H)
    (yStar uStar : Fin m → H) (i : Fin m) (Δy : H) : Set H :=
  {Δu : H | uStar i + Δu ∈ Φ i (yStar i + Δy)}

/-- Membership characterization for `shiftedOracle`. -/
@[simp]
theorem mem_shiftedOracle_iff {m : ℕ} {H : Type*} [Add H] (Φ : Fin m → H → Set H)
    (yStar uStar : Fin m → H) (i : Fin m) (Δy Δu : H) :
    Δu ∈ shiftedOracle Φ yStar uStar i Δy ↔ uStar i + Δu ∈ Φ i (yStar i + Δy) :=
  Iff.rfl

/-- Equilibrium shift lemma: if `(ξ, y, u)` is a trajectory of `(sys, Φ)` and
`(ξStar, yStar, uStar)` is an equilibrium of `(sys, Φ)`, then the error trajectory
`(ξ k - ξStar, y k - yStar, u k - uStar)` is a trajectory of `sys` in feedback with
`shiftedOracle Φ yStar uStar`, and `(0, 0, 0)` is an equilibrium of the shifted system. -/
theorem isLTIFeedbackTrajectory_sub_equilibrium {n m : ℕ} {H : Type*}
    [AddCommGroup H] [Module ℝ H] {sys : LTIFeedbackSystem n m} {Φ : Fin m → H → Set H}
    {ξ : ℕ → Fin n → H} {y u : ℕ → Fin m → H}
    {ξStar : Fin n → H} {yStar uStar : Fin m → H}
    (htraj : IsLTIFeedbackTrajectory sys Φ ξ y u)
    (heq : IsLTIFeedbackEquilibrium sys Φ ξStar yStar uStar) :
    IsLTIFeedbackTrajectory sys (shiftedOracle Φ yStar uStar)
        (fun k ↦ ξ k - ξStar) (fun k ↦ y k - yStar) (fun k ↦ u k - uStar) ∧
      IsLTIFeedbackEquilibrium sys (shiftedOracle Φ yStar uStar) 0 0 0 := by
  obtain ⟨hξ, hy, hΦ⟩ := htraj
  obtain ⟨hξs, hys, hΦs⟩ := heq
  refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_, fun k i ↦ ?_⟩, ⟨by simp, by simp, fun i ↦ by simpa using hΦs i⟩⟩
  · calc
      ξ (k + 1) - ξStar
          = (MonotoneOperator.kroneckerAct sys.A (ξ k) +
              MonotoneOperator.kroneckerAct sys.B (u k)) -
            (MonotoneOperator.kroneckerAct sys.A ξStar +
              MonotoneOperator.kroneckerAct sys.B uStar) := by
          conv_lhs => rw [hξ k, hξs]
      _ = MonotoneOperator.kroneckerAct sys.A (ξ k - ξStar) +
            MonotoneOperator.kroneckerAct sys.B (u k - uStar) := by
          rw [← sub_add_sub_comm, MonotoneOperator.kroneckerAct_sub,
            MonotoneOperator.kroneckerAct_sub]
  · calc
      y k - yStar
          = (MonotoneOperator.kroneckerAct sys.C (ξ k) +
              MonotoneOperator.kroneckerAct sys.D (u k)) -
            (MonotoneOperator.kroneckerAct sys.C ξStar +
              MonotoneOperator.kroneckerAct sys.D uStar) := by
          conv_lhs => rw [hy k, hys]
      _ = MonotoneOperator.kroneckerAct sys.C (ξ k - ξStar) +
            MonotoneOperator.kroneckerAct sys.D (u k - uStar) := by
          rw [← sub_add_sub_comm, MonotoneOperator.kroneckerAct_sub,
            MonotoneOperator.kroneckerAct_sub]
  · simp only [mem_shiftedOracle_iff, Pi.sub_apply, add_sub_cancel]
    exact hΦ k i

end LTIFeedback

/-! ### Dimension-Independent Kronecker Scalability and Quadratic Storage Coercivity -/

section KroneckerScalability

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Dimension-free LMI sufficiency: if `(-M).PosSemidef` for a finite real matrix
`M : Matrix ι ι ℝ`, then `MonotoneOperator.kroneckerQuadForm M v ≤ 0` for every vector `v : ι → H`
on any (possibly infinite-dimensional) real inner product space `H`. -/
theorem kroneckerQuadForm_nonpos_of_neg_posSemidef {M : Matrix ι ι ℝ} (hM : (-M).PosSemidef)
    (v : ι → H) :
    MonotoneOperator.kroneckerQuadForm M v ≤ 0 := by
  have hnn := MonotoneOperator.kroneckerQuadForm_nonneg_of_posSemidef hM v
  rw [MonotoneOperator.kroneckerQuadForm_neg_matrix] at hnn
  linarith

/-- Evaluation of `MonotoneOperator.kroneckerQuadForm M` along rank-one tensor vectors
`fun i ↦ z i • e` for `z : ι → ℝ` and `e : H`. -/
theorem kroneckerQuadForm_smul_const (M : Matrix ι ι ℝ) (z : ι → ℝ) (e : H) :
    MonotoneOperator.kroneckerQuadForm M (fun i ↦ z i • e) = (z ⬝ᵥ (M *ᵥ z)) * ‖e‖ ^ 2 := by
  rw [MonotoneOperator.kroneckerQuadForm_eq_sum_sum]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, dotProduct,
    Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Dimension-free LMI necessity: if `H` is a nontrivial real inner product space, `M` is
Hermitian (`Mᴴ = M`), and `MonotoneOperator.kroneckerQuadForm M v ≤ 0` for all `v : ι → H`,
then `(-M).PosSemidef`. -/
theorem neg_posSemidef_of_kroneckerQuadForm_nonpos [Nontrivial H] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (hquad : ∀ v : ι → H, MonotoneOperator.kroneckerQuadForm M v ≤ 0) :
    (-M).PosSemidef := by
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  have he_sq_pos : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM.neg fun z ↦ ?_
  have hv := hquad (fun i ↦ z i • e)
  rw [kroneckerQuadForm_smul_const] at hv
  have hz_nonpos : z ⬝ᵥ (M *ᵥ z) ≤ 0 := nonpos_of_mul_nonpos_left hv he_sq_pos
  have hneg : star z ⬝ᵥ ((-M) *ᵥ z) = -(z ⬝ᵥ (M *ᵥ z)) := by
    simp [Matrix.neg_mulVec, dotProduct_neg]
  linarith

/-- Kronecker scalability equivalence: on any nontrivial real inner product space `H`, a
Hermitian matrix `M : Matrix ι ι ℝ` satisfies `MonotoneOperator.kroneckerQuadForm M v ≤ 0` for
all `v : ι → H` if and only if `(-M).PosSemidef`. -/
theorem kroneckerQuadForm_nonpos_iff_neg_posSemidef [Nontrivial H] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) :
    (∀ v : ι → H, MonotoneOperator.kroneckerQuadForm M v ≤ 0) ↔ (-M).PosSemidef :=
  ⟨neg_posSemidef_of_kroneckerQuadForm_nonpos hM, kroneckerQuadForm_nonpos_of_neg_posSemidef⟩

/-- Conic S-procedure relaxation for Kronecker quadratic forms: if
`((∑ i ∈ s, lam i • N i) - M).PosSemidef` with nonnegative multipliers `lam i ≥ 0` on `s`, then
`MonotoneOperator.kroneckerQuadForm M v` is at most
`∑ i ∈ s, lam i * MonotoneOperator.kroneckerQuadForm (N i) v`, and in particular
`MonotoneOperator.kroneckerQuadForm M v ≤ 0` whenever each
`MonotoneOperator.kroneckerQuadForm (N i) v ≤ 0`. -/
theorem kroneckerQuadForm_le_sum_smul_of_lmi {κ : Type*} {M : Matrix ι ι ℝ} {N : κ → Matrix ι ι ℝ}
    {s : Finset κ} {lam : κ → ℝ} (hlmi : ((∑ i ∈ s, lam i • N i) - M).PosSemidef) (v : ι → H) :
    MonotoneOperator.kroneckerQuadForm M v ≤
      ∑ i ∈ s, lam i * MonotoneOperator.kroneckerQuadForm (N i) v := by
  classical
  have hsum : MonotoneOperator.kroneckerQuadForm (∑ i ∈ s, lam i • N i) v =
      ∑ i ∈ s, lam i * MonotoneOperator.kroneckerQuadForm (N i) v := by
    clear hlmi
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        MonotoneOperator.kroneckerQuadForm_add_matrix,
        MonotoneOperator.kroneckerQuadForm_smul_matrix, ih]
  have hle := MonotoneOperator.kroneckerQuadForm_le_of_posSemidef_sub hlmi v
  rwa [hsum] at hle

/-- Corollary of `kroneckerQuadForm_le_sum_smul_of_lmi`: when each supply form
`MonotoneOperator.kroneckerQuadForm (N i) v` is nonpositive and `lam i ≥ 0`, the LMI
`((∑ i ∈ s, lam i • N i) - M).PosSemidef` implies `MonotoneOperator.kroneckerQuadForm M v ≤ 0`. -/
theorem kroneckerQuadForm_nonpos_of_sum_smul_lmi {κ : Type*} {M : Matrix ι ι ℝ}
    {N : κ → Matrix ι ι ℝ} {s : Finset κ} {lam : κ → ℝ}
    (hlmi : ((∑ i ∈ s, lam i • N i) - M).PosSemidef)
    (hlam : ∀ i ∈ s, 0 ≤ lam i)
    {v : ι → H} (hN : ∀ i ∈ s, MonotoneOperator.kroneckerQuadForm (N i) v ≤ 0) :
    MonotoneOperator.kroneckerQuadForm M v ≤ 0 := by
  refine (kroneckerQuadForm_le_sum_smul_of_lmi hlmi v).trans ?_
  exact Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i hi) (hN i hi)

/-- Lower quadratic coercivity for a quadratic storage function `ξ ↦ kroneckerQuadForm P ξ`
induced by a positive definite matrix `P : Matrix ι ι ℝ` on any real inner product space `H`. -/
theorem exists_pos_mul_sum_norm_sq_le_quadStorage_of_posDef {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ c₁ > 0, ∀ ξ : ι → H, c₁ * ∑ i, ‖ξ i‖ ^ 2 ≤ MonotoneOperator.kroneckerQuadForm P ξ :=
  MonotoneOperator.exists_pos_mul_sum_norm_sq_le_kroneckerQuadForm_of_posDef hP

/-- Upper quadratic bound for `ξ ↦ kroneckerQuadForm P ξ` for any matrix `P : Matrix ι ι ℝ` on
any real inner product space `H`. -/
theorem exists_pos_mul_quadStorage_le_sum_norm_sq (P : Matrix ι ι ℝ) :
    ∃ c₂ > 0, ∀ ξ : ι → H, MonotoneOperator.kroneckerQuadForm P ξ ≤ c₂ * ∑ i, ‖ξ i‖ ^ 2 := by
  let fNorm := Real.sqrt (∑ i, ∑ j, (P i j) ^ 2)
  refine ⟨1 + fNorm, by positivity, fun ξ ↦ ?_⟩
  have hcs_inner : MonotoneOperator.kroneckerQuadForm P ξ ≤
      ∑ i, ‖MonotoneOperator.kroneckerAct P ξ i‖ * ‖ξ i‖ :=
    Finset.sum_le_sum fun i _ ↦ real_inner_le_norm _ _
  have hcs_sq : (∑ i, ‖MonotoneOperator.kroneckerAct P ξ i‖ * ‖ξ i‖) ^ 2 ≤
      (fNorm * ∑ i, ‖ξ i‖ ^ 2) ^ 2 := by
    have hf_nonneg : 0 ≤ ∑ i, ∑ j, (P i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc
      (∑ i, ‖MonotoneOperator.kroneckerAct P ξ i‖ * ‖ξ i‖) ^ 2
          ≤ (∑ i, ‖MonotoneOperator.kroneckerAct P ξ i‖ ^ 2) * (∑ i, ‖ξ i‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i ↦ ‖MonotoneOperator.kroneckerAct P ξ i‖) (fun i ↦ ‖ξ i‖)
      _ ≤ ((∑ i, ∑ j, (P i j) ^ 2) * ∑ i, ‖ξ i‖ ^ 2) * ∑ i, ‖ξ i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (MonotoneOperator.sum_norm_sq_kroneckerAct_le P ξ)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (fNorm * ∑ i, ‖ξ i‖ ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hf_nonneg, sq, mul_assoc]
  have hcs : ∑ i, ‖MonotoneOperator.kroneckerAct P ξ i‖ * ‖ξ i‖ ≤ fNorm * ∑ i, ‖ξ i‖ ^ 2 :=
    le_of_sq_le_sq hcs_sq
      (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hstep : fNorm * ∑ i, ‖ξ i‖ ^ 2 ≤ (1 + fNorm) * ∑ i, ‖ξ i‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact hcs_inner.trans (hcs.trans hstep)

/-- End-to-end quadratic storage certificate on `PiLp 2 (fun _ : ι ↦ H)`: if `P.PosDef`,
`0 ≤ ρ`, and the quadratic storage `V(ξ) = kroneckerQuadForm P (WithLp.ofLp ξ)` satisfies
`V(ξ (k + 1) - ξStar) - ρ ^ 2 * V(ξ k - ξStar) ≤ S k` with `S k ≤ 0`, then `ξ` converges
geometrically to `ξStar` with rate `ρ`. -/
theorem hasGeometricRate_of_quadStorage_dissipation {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {ξ : ℕ → PiLp 2 (fun _ : ι ↦ H)} {ξStar : PiLp 2 (fun _ : ι ↦ H)}
    {S : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdiss : ∀ k : ℕ,
      MonotoneOperator.kroneckerQuadForm P (WithLp.ofLp (ξ (k + 1) - ξStar)) -
        ρ ^ 2 * MonotoneOperator.kroneckerQuadForm P (WithLp.ofLp (ξ k - ξStar)) ≤ S k)
    (hS : ∀ k : ℕ, S k ≤ 0) :
    HasGeometricRate ρ ξ ξStar := by
  obtain ⟨c₁, hc₁, hlow⟩ := exists_pos_mul_sum_norm_sq_le_quadStorage_of_posDef (H := H) hP
  obtain ⟨c₂, hc₂, hup⟩ := exists_pos_mul_quadStorage_le_sum_norm_sq (H := H) P
  refine (dissipation_geometric_lyapunov
    (V := fun x : PiLp 2 (fun _ : ι ↦ H) ↦
      MonotoneOperator.kroneckerQuadForm P (WithLp.ofLp (x - ξStar)))
    hρ hc₁ hc₂ hdiss hS (fun k ↦ ?_) ?_).2
  · rw [PiLp.norm_sq_eq_of_L2]
    exact hlow (WithLp.ofLp (ξ k - ξStar))
  · rw [PiLp.norm_sq_eq_of_L2]
    exact hup (WithLp.ofLp (ξ 0 - ξStar))

end KroneckerScalability

end Papers.arxiv_2205_14264
