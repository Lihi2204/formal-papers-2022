module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Jiang, Jason Xu, "The Stochastic
   Proximal Distance Algorithm", arXiv:2210.12277 (v4), https://arxiv.org/abs/2210.12277.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Order.Compact

/-!
# Standing Assumptions and Unique Constrained Minimizer (`arXiv:2210.12277v4`)

Standing assumptions, penalty schedules, finite-sum objectives, and existence/uniqueness of the
constrained minimizer for *The Stochastic Proximal Distance Algorithm* (`arXiv:2210.12277v4`).

## Main declarations

* `Papers.«arxiv-2210.12277».penaltySchedule`,
  `Papers.«arxiv-2210.12277».IsRobbinsMonroPenalty`: polynomial penalty schedule
  `ρ_k = ρ_1 * k^γ` with `1 / 2 < γ ≤ 1`, together with Robbins–Monro series divergence and
  square-summability.
* `Papers.«arxiv-2210.12277».IsCoerciveReal`,
  `Papers.«arxiv-2210.12277».IsConvexCoerciveProblem`,
  `Papers.«arxiv-2210.12277».finiteSumAvg`,
  `Papers.«arxiv-2210.12277».HasConvexDiffComponents`,
  `Papers.«arxiv-2210.12277».HasUniformLipschitzGrad`,
  `Papers.«arxiv-2210.12277».IsStronglyConvexAtMin`: problem assumptions and finite-sum gradient
  and smoothness inheritance.
* `Papers.«arxiv-2210.12277».existsUnique_constrainedMin`,
  `Papers.«arxiv-2210.12277».constrainedMin`: existence and uniqueness of the constrained
  minimizer on a nonempty closed convex set for a continuous, strictly convex, coercive objective.

## Source correspondence

Read against `main.tex` (`arXiv:2210.12277v4`):

* `\label{obj_intro}`: `finiteSumAvg`.
* `\label{rm_cond}` & line 227: `penaltySchedule`, `IsRobbinsMonroPenalty`,
  `not_summable_inv_penaltySchedule`, `summable_inv_sq_penaltySchedule`.
* `\label{conv_FC}`: `IsCoerciveReal`, `IsConvexCoerciveProblem`.
* `\label{prop_unique}`: `existsUnique_constrainedMin`, `constrainedMin`.
* `\label{conv_com}`: `HasConvexDiffComponents`.
* `\label{lsmooth}`: `HasUniformLipschitzGrad`.
* `\label{strong_conv}`: `IsStronglyConvexAtMin`, `strongConvexOn_isStronglyConvexAtMin`.

Standing domain conventions: `C.Nonempty` and `0 < ρ₁`, `0 < n`, `0 < μ`.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2210_12277

/-! ### Polynomial penalty schedule and Robbins–Monro series conditions -/

section PenaltySchedule

/-- Polynomial penalty schedule `ρ_k = ρ₁ * k^γ` (`main.tex` Assumption `rm_cond`). -/
noncomputable def penaltySchedule (ρ₁ γ : ℝ) (k : ℕ) : ℝ :=
  ρ₁ * (k : ℝ) ^ γ

/-- Definitional equation for `penaltySchedule`. -/
theorem penaltySchedule_def (ρ₁ γ : ℝ) (k : ℕ) :
    penaltySchedule ρ₁ γ k = ρ₁ * (k : ℝ) ^ γ := (rfl)

/-- Evaluation of `penaltySchedule` at step `k`. -/
@[simp, grind =]
theorem penaltySchedule_apply (ρ₁ γ : ℝ) (k : ℕ) :
    penaltySchedule ρ₁ γ k = ρ₁ * (k : ℝ) ^ γ := (rfl)

/-- At `k = 1`, the polynomial penalty schedule equals `ρ₁`. -/
theorem penaltySchedule_one (ρ₁ γ : ℝ) : penaltySchedule ρ₁ γ 1 = ρ₁ := by
  simp

/-- Positivity of `penaltySchedule ρ₁ γ k` for `0 < ρ₁` and `1 ≤ k`. -/
theorem penaltySchedule_pos {ρ₁ γ : ℝ} (hρ₁ : 0 < ρ₁) {k : ℕ} (hk : 1 ≤ k) :
    0 < penaltySchedule ρ₁ γ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [penaltySchedule_def]
  exact mul_pos hρ₁ (Real.rpow_pos_of_pos hk_pos γ)

/-- Standing polynomial penalty condition (`main.tex` Assumption `rm_cond`): `0 < ρ₁` and
`1 / 2 < γ ≤ 1`. -/
def IsRobbinsMonroPenalty (ρ₁ γ : ℝ) : Prop :=
  0 < ρ₁ ∧ 1 / 2 < γ ∧ γ ≤ 1

/-- Definitional equation for `IsRobbinsMonroPenalty`. -/
theorem isRobbinsMonroPenalty_def (ρ₁ γ : ℝ) :
    IsRobbinsMonroPenalty ρ₁ γ = (0 < ρ₁ ∧ 1 / 2 < γ ∧ γ ≤ 1) := (rfl)

/-- Characterization of `IsRobbinsMonroPenalty`. -/
@[simp, grind =]
theorem isRobbinsMonroPenalty_iff {ρ₁ γ : ℝ} :
    IsRobbinsMonroPenalty ρ₁ γ ↔ 0 < ρ₁ ∧ 1 / 2 < γ ∧ γ ≤ 1 := (Iff.rfl)

/-- Under `IsRobbinsMonroPenalty ρ₁ γ`, the sum of inverse penalties `∑_{k=1}^∞ 1 / ρ_k`
diverges (`main.tex:227`). -/
theorem not_summable_inv_penaltySchedule {ρ₁ γ : ℝ} (h : IsRobbinsMonroPenalty ρ₁ γ) :
    ¬ Summable (fun k : ℕ ↦ (penaltySchedule ρ₁ γ (k + 1))⁻¹) := by
  rcases isRobbinsMonroPenalty_iff.mp h with ⟨hρ₁, _, hγ1⟩
  have hdiv : ¬ Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-γ)) := by
    have hnat : ¬ Summable (fun k : ℕ ↦ ((k : ℝ)) ^ (-γ)) := by
      rw [Real.summable_nat_rpow]
      linarith
    rwa [← summable_nat_add_iff 1] at hnat
  intro hsum
  have hmul : Summable (fun k : ℕ ↦ ρ₁ * (penaltySchedule ρ₁ γ (k + 1))⁻¹) :=
    hsum.mul_left ρ₁
  have heq : (fun k : ℕ ↦ ρ₁ * (penaltySchedule ρ₁ γ (k + 1))⁻¹) =
      fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-γ) := by
    ext k
    simp only [penaltySchedule_apply, mul_inv]
    rw [← mul_assoc, mul_inv_cancel₀ hρ₁.ne', one_mul, Real.rpow_neg (Nat.cast_nonneg _)]
  rw [heq] at hmul
  exact hdiv hmul

/-- For `1 / 2 < γ`, the series `∑_{k=1}^∞ 1 / k^(2γ)` is summable. -/
theorem summable_inv_two_mul_gamma_of_half_lt {γ : ℝ} (hγ : 1 / 2 < γ) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(2 * γ))) := by
  have hnat : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * γ))) := by
    rw [Real.summable_nat_rpow]
    linarith
  exact (summable_nat_add_iff 1).mpr hnat

/-- Under `IsRobbinsMonroPenalty ρ₁ γ`, the series `∑_{k=1}^∞ 1 / k^(2γ)` is summable. -/
theorem summable_inv_two_mul_gamma {ρ₁ γ : ℝ} (h : IsRobbinsMonroPenalty ρ₁ γ) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(2 * γ))) :=
  summable_inv_two_mul_gamma_of_half_lt (isRobbinsMonroPenalty_iff.mp h).2.1

/-- Under `IsRobbinsMonroPenalty ρ₁ γ`, the sum of squared inverse penalties `∑_{k=1}^∞ 1 / ρ_k^2`
is finite (`main.tex:227`). -/
theorem summable_inv_sq_penaltySchedule {ρ₁ γ : ℝ} (h : IsRobbinsMonroPenalty ρ₁ γ) :
    Summable (fun k : ℕ ↦ ((penaltySchedule ρ₁ γ (k + 1)) ^ 2)⁻¹) := by
  have hsum := (summable_inv_two_mul_gamma h).mul_left (ρ₁ ^ 2)⁻¹
  refine hsum.congr fun k ↦ ?_
  have hk_nonneg : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
  rw [penaltySchedule_apply, mul_pow, mul_inv, mul_comm]
  rw [← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ γ) 2, ← Real.rpow_mul hk_nonneg,
    Real.rpow_neg hk_nonneg]
  simp only [Nat.cast_ofNat, mul_comm γ 2]
  rw [mul_comm]

/-- Series constant `s := ∑_{k=1}^∞ k^(-2γ)` from `main.tex` Proposition `prop_bound`. -/
noncomputable def invTwoGammaSum (γ : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(2 * γ))

/-- Definitional formula for `invTwoGammaSum`. -/
theorem invTwoGammaSum_def (γ : ℝ) :
    invTwoGammaSum γ = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(2 * γ)) := (rfl)

/-- Positivity of `invTwoGammaSum γ` for `1 / 2 < γ`. -/
theorem invTwoGammaSum_pos {γ : ℝ} (hγ : 1 / 2 < γ) : 0 < invTwoGammaSum γ := by
  have hsum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(2 * γ))) :=
    summable_inv_two_mul_gamma_of_half_lt hγ
  rw [invTwoGammaSum_def]
  exact hsum.tsum_pos (fun _ ↦ by positivity) 0 (by simp)

/-- Relation between the convergent series `∑_{k=1}^∞ 1 / ρ_k^2` and `invTwoGammaSum γ / ρ₁^2`
under `IsRobbinsMonroPenalty ρ₁ γ`. -/
theorem hasSum_inv_sq_penaltySchedule {ρ₁ γ : ℝ} (h : IsRobbinsMonroPenalty ρ₁ γ) :
    HasSum (fun k : ℕ ↦ ((penaltySchedule ρ₁ γ (k + 1)) ^ 2)⁻¹)
      (invTwoGammaSum γ / ρ₁ ^ 2) := by
  have heq : (fun k : ℕ ↦ ((penaltySchedule ρ₁ γ (k + 1)) ^ 2)⁻¹) =
      fun k : ℕ ↦ (ρ₁ ^ 2)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (-(2 * γ)) := by
    ext k
    have hk_nonneg : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
    rw [penaltySchedule_apply, mul_pow, mul_inv, mul_comm]
    rw [← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ γ) 2, ← Real.rpow_mul hk_nonneg,
      Real.rpow_neg hk_nonneg, Nat.cast_ofNat, mul_comm γ 2, mul_comm]
  rw [heq, div_eq_inv_mul, invTwoGammaSum_def]
  exact (summable_inv_two_mul_gamma h).hasSum.mul_left (ρ₁ ^ 2)⁻¹

/-- Relation between `∑_{k=1}^∞ 1 / ρ_k^2` and `invTwoGammaSum γ / ρ₁^2`. -/
theorem tsum_inv_sq_penaltySchedule (ρ₁ γ : ℝ) :
    (∑' k : ℕ, ((penaltySchedule ρ₁ γ (k + 1)) ^ 2)⁻¹) = invTwoGammaSum γ / ρ₁ ^ 2 := by
  have heq : (fun k : ℕ ↦ ((penaltySchedule ρ₁ γ (k + 1)) ^ 2)⁻¹) =
      fun k : ℕ ↦ (ρ₁ ^ 2)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (-(2 * γ)) := by
    ext k
    have hk_nonneg : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
    rw [penaltySchedule_apply, mul_pow, mul_inv, mul_comm]
    rw [← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ γ) 2, ← Real.rpow_mul hk_nonneg,
      Real.rpow_neg hk_nonneg, Nat.cast_ofNat, mul_comm γ 2, mul_comm]
  rw [heq, tsum_mul_left, invTwoGammaSum_def, div_eq_inv_mul]

end PenaltySchedule

/-! ### Coercivity, convex-coercive constraint problems, and finite-sum structure -/

section ProblemAssumptions

variable {E : Type*}

/-- Coercivity of a real-valued objective `F : E → ℝ`: `F x → +∞` as `‖x‖ → +∞`. -/
def IsCoerciveReal [Norm E] (F : E → ℝ) : Prop :=
  Tendsto F (comap norm atTop) atTop

/-- Definitional formula for `IsCoerciveReal`. -/
theorem isCoerciveReal_def [Norm E] (F : E → ℝ) :
    IsCoerciveReal F = Tendsto F (comap norm atTop) atTop := (rfl)

/-- Threshold characterization of `IsCoerciveReal`. -/
theorem isCoerciveReal_iff [Norm E] {F : E → ℝ} :
    IsCoerciveReal F ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ F x := by
  rw [isCoerciveReal_def, Filter.tendsto_atTop]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · rcases Filter.mem_comap.mp (h M) with ⟨s, hs, hsub⟩
    rcases Filter.mem_atTop_sets.mp hs with ⟨R, hR⟩
    exact ⟨R, fun x hx ↦ hsub (hR ‖x‖ hx)⟩
  · rcases h M with ⟨R, hR⟩
    exact Filter.mem_comap.mpr ⟨Ici R, Ici_mem_atTop R, fun x hx ↦ hR x hx⟩

/-- Boundedness of every sublevel set `{x | F x ≤ M}` of a coercive function. -/
theorem IsCoerciveReal.isBounded_sublevel [SeminormedAddCommGroup E] {F : E → ℝ}
    (hF : IsCoerciveReal F) (M : ℝ) : Bornology.IsBounded {x : E | F x ≤ M} := by
  obtain ⟨R, hR⟩ := isCoerciveReal_iff.mp hF (M + 1)
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  refine ⟨max R 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  have hxR : R ≤ ‖x‖ := (le_max_left R 0).trans (not_le.mp hlt).le
  have hle : M + 1 ≤ F x := hR x hxR
  have hmem : F x ≤ M := hx
  linarith

/-- Standing problem hypothesis (`main.tex` Assumption `conv_FC`): `C` is nonempty, closed, and
convex, and `F` is continuous, globally strictly convex, and coercive. -/
def IsConvexCoerciveProblem [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (F : E → ℝ) : Prop :=
  C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ Continuous F ∧
    StrictConvexOn ℝ univ F ∧ IsCoerciveReal F

/-- Definitional formula for `IsConvexCoerciveProblem`. -/
theorem isConvexCoerciveProblem_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (F : E → ℝ) :
    IsConvexCoerciveProblem C F =
      (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ Continuous F ∧
        StrictConvexOn ℝ univ F ∧ IsCoerciveReal F) := (rfl)

/-- Characterization of `IsConvexCoerciveProblem`. -/
@[simp, grind =]
theorem isConvexCoerciveProblem_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {F : E → ℝ} :
    IsConvexCoerciveProblem C F ↔
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ Continuous F ∧
        StrictConvexOn ℝ univ F ∧ IsCoerciveReal F := (Iff.rfl)

/-- **Proposition 1 (`main.tex` `\label{prop_unique}`)**: under `IsConvexCoerciveProblem C F` in
a proper normed space, there exists a unique constrained minimizer `θ_* ∈ C` of `F` on `C`. -/
theorem existsUnique_constrainedMin [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {C : Set E} {F : E → ℝ} (h : IsConvexCoerciveProblem C F) :
    ∃! θstar : E, θstar ∈ C ∧ IsMinOn F C θstar := by
  rcases isConvexCoerciveProblem_iff.mp h with
    ⟨⟨θ₀, hθ₀⟩, hC_closed, hC_conv, hF_cont, hF_sconv, hF_coer⟩
  let C' : Set E := C ∩ {θ : E | F θ ≤ F θ₀}
  have hC'_closed : IsClosed C' := hC_closed.inter (isClosed_le hF_cont continuous_const)
  have hC'_bdd : Bornology.IsBounded C' :=
    (hF_coer.isBounded_sublevel (F θ₀)).subset inter_subset_right
  have hC'_compact : IsCompact C' := Metric.isCompact_of_isClosed_isBounded hC'_closed hC'_bdd
  have hC'_ne : C'.Nonempty := ⟨θ₀, hθ₀, show F θ₀ ≤ F θ₀ from le_rfl⟩
  obtain ⟨θstar, ⟨hθstar_C, _⟩, hθstar_min⟩ :=
    hC'_compact.exists_isMinOn hC'_ne hF_cont.continuousOn
  have hmin : IsMinOn F C θstar := by
    intro θ hθ
    by_cases hle : F θ ≤ F θ₀
    · exact hθstar_min ⟨hθ, hle⟩
    · have h0 : F θstar ≤ F θ₀ := hθstar_min ⟨hθ₀, show F θ₀ ≤ F θ₀ from le_rfl⟩
      exact h0.trans (not_le.mp hle).le
  refine ⟨θstar, ⟨hθstar_C, hmin⟩, fun θ' ⟨hθ'_C, hθ'_min⟩ ↦ ?_⟩
  by_contra hne
  have hmid : (2⁻¹ : ℝ) • θ' + (1 - 2⁻¹ : ℝ) • θstar ∈ C :=
    hC_conv hθ'_C hθstar_C (by norm_num) (by norm_num) (by norm_num)
  have hlt := hF_sconv.2 (mem_univ θ') (mem_univ θstar) hne (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (0 : ℝ) < 1 - 2⁻¹) (by norm_num)
  have heq : F θ' = F θstar := le_antisymm (hθ'_min hθstar_C) (hmin hθ'_C)
  have hmin_mid : F θstar ≤ F ((2⁻¹ : ℝ) • θ' + (1 - 2⁻¹ : ℝ) • θstar) := hmin hmid
  simp only [smul_eq_mul] at hlt
  linarith

/-- The unique constrained minimizer `θ_* = argmin_{θ ∈ C} F(θ)` under
`IsConvexCoerciveProblem C F`. -/
noncomputable def constrainedMin [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {C : Set E} {F : E → ℝ} (h : IsConvexCoerciveProblem C F) : E :=
  Classical.choose (existsUnique_constrainedMin h).exists

/-- The constrained minimizer belongs to the constraint set `C`. -/
theorem constrainedMin_mem [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {C : Set E} {F : E → ℝ} (h : IsConvexCoerciveProblem C F) :
    constrainedMin h ∈ C :=
  (Classical.choose_spec (existsUnique_constrainedMin h).exists).1

/-- The constrained minimizer minimizes `F` over `C`. -/
theorem isMinOn_constrainedMin [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {C : Set E} {F : E → ℝ} (h : IsConvexCoerciveProblem C F) :
    IsMinOn F C (constrainedMin h) :=
  (Classical.choose_spec (existsUnique_constrainedMin h).exists).2

/-- Uniqueness of the constrained minimizer `constrainedMin h`. -/
theorem eq_constrainedMin_of_isMinOn [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {C : Set E} {F : E → ℝ} (h : IsConvexCoerciveProblem C F) {θ : E} (hθ : θ ∈ C)
    (hmin : IsMinOn F C θ) : θ = constrainedMin h :=
  (existsUnique_constrainedMin h).unique ⟨hθ, hmin⟩
    ⟨constrainedMin_mem h, isMinOn_constrainedMin h⟩

/-- Finite-sum objective `F θ = n⁻¹ * ∑ i : Fin n, f i θ` (`main.tex` `\eqref{obj_intro}`). -/
noncomputable def finiteSumAvg {n : ℕ} (f : Fin n → E → ℝ) (θ : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i θ

/-- Definitional formula for `finiteSumAvg`. -/
theorem finiteSumAvg_def {n : ℕ} (f : Fin n → E → ℝ) (θ : E) :
    finiteSumAvg f θ = (n : ℝ)⁻¹ * ∑ i : Fin n, f i θ := (rfl)

/-- Evaluation formula for `finiteSumAvg`. -/
@[simp, grind =]
theorem finiteSumAvg_apply {n : ℕ} (f : Fin n → E → ℝ) (θ : E) :
    finiteSumAvg f θ = (n : ℝ)⁻¹ * ∑ i : Fin n, f i θ := (rfl)

/-- Componentwise convex differentiability (`main.tex` Assumption `conv_com`). -/
def HasConvexDiffComponents [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (f : Fin n → E → ℝ) (g : Fin n → E → E) : Prop :=
  0 < n ∧ ∀ i : Fin n, ConvexOn ℝ univ (f i) ∧ ∀ x : E, HasFDerivAt (f i) (innerSL ℝ (g i x)) x

/-- Definitional formula for `HasConvexDiffComponents`. -/
theorem hasConvexDiffComponents_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (f : Fin n → E → ℝ) (g : Fin n → E → E) :
    HasConvexDiffComponents f g =
      (0 < n ∧ ∀ i : Fin n, ConvexOn ℝ univ (f i) ∧
        ∀ x : E, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) := (rfl)

/-- Characterization of `HasConvexDiffComponents`. -/
@[simp, grind =]
theorem hasConvexDiffComponents_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} :
    HasConvexDiffComponents f g ↔
      0 < n ∧ ∀ i : Fin n, ConvexOn ℝ univ (f i) ∧
        ∀ x : E, HasFDerivAt (f i) (innerSL ℝ (g i x)) x := (Iff.rfl)

/-- Under `HasConvexDiffComponents f g`, the finite-sum objective `finiteSumAvg f` is convex on
`Set.univ`. -/
theorem HasConvexDiffComponents.convexOn_finiteSumAvg [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (h : HasConvexDiffComponents f g) :
    ConvexOn ℝ univ (finiteSumAvg f) := by
  have hc := (hasConvexDiffComponents_iff.mp h).2
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [finiteSumAvg_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, f i (a • x + b • y) ≤
      a * ∑ i : Fin n, f i x + b * ∑ i : Fin n, f i y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (hc i).1.2 (mem_univ x) (mem_univ y) ha hb hab
    simpa only [smul_eq_mul] using hi
  have hnn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, f i (a • x + b • y)
      ≤ (n : ℝ)⁻¹ * (a * ∑ i : Fin n, f i x + b * ∑ i : Fin n, f i y) :=
        mul_le_mul_of_nonneg_left hsum hnn
    _ = a * ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x) + b * ((n : ℝ)⁻¹ * ∑ i : Fin n, f i y) := by ring

/-- Under `HasConvexDiffComponents f g`, `finiteSumAvg f` has Fréchet gradient
`n⁻¹ • ∑ i, g i x` at every `x`. -/
theorem HasConvexDiffComponents.hasFDerivAt_finiteSumAvg [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (h : HasConvexDiffComponents f g) (x : E) :
    HasFDerivAt (finiteSumAvg f) (innerSL ℝ ((n : ℝ)⁻¹ • ∑ i : Fin n, g i x)) x := by
  have hc := (hasConvexDiffComponents_iff.mp h).2
  have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin n, f i z)
      (∑ i : Fin n, innerSL ℝ (g i x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hc i).2 x
  have hsmul : HasFDerivAt (fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, f i z)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (g i x)) x :=
    hsum.const_smul (n : ℝ)⁻¹
  have heq : finiteSumAvg f = fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, f i z := by
    ext z
    simp [smul_eq_mul]
  rw [heq]
  refine hsmul.congr_fderiv ?_
  ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_smul_left, sum_inner]

/-- Uniform componentwise `L`-Lipschitz gradient assumption (`main.tex` Assumption `lsmooth`). -/
def HasUniformLipschitzGrad [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L : ℝ) (f : Fin n → E → ℝ) (g : Fin n → E → E) : Prop :=
  ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)

/-- Definitional formula for `HasUniformLipschitzGrad`. -/
theorem hasUniformLipschitzGrad_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (L : ℝ) (f : Fin n → E → ℝ) (g : Fin n → E → E) :
    HasUniformLipschitzGrad L f g = ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i) := (rfl)

/-- Characterization of `HasUniformLipschitzGrad`. -/
@[simp, grind =]
theorem hasUniformLipschitzGrad_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {L : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E} :
    HasUniformLipschitzGrad L f g ↔ ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i) :=
  (Iff.rfl)

/-- Under `HasUniformLipschitzGrad L f g` with `0 < n`, `finiteSumAvg f` satisfies
`TauCeti.HasLipschitzGrad L`. -/
theorem HasUniformLipschitzGrad.hasLipschitzGrad_finiteSumAvg [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (h : HasUniformLipschitzGrad L f g) :
    TauCeti.HasLipschitzGrad L (finiteSumAvg f) (fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g i x) := by
  have hu := hasUniformLipschitzGrad_iff.mp h
  have hL : 0 ≤ L := (hu ⟨0, hn⟩).nonneg
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin n, f i z)
        (∑ i : Fin n, innerSL ℝ (g i x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hu i).hasFDerivAt x
    have hsmul : HasFDerivAt (fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, f i z)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (g i x)) x :=
      hsum.const_smul (n : ℝ)⁻¹
    have heq : finiteSumAvg f = fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, f i z := by
      ext z
      simp [smul_eq_mul]
    rw [heq]
    refine hsmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_smul_left, sum_inner]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (g i x - g i y)‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hu i).lipschitz x y)
            (by positivity)
      _ = L * ‖x - y‖ := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_ne]

/-- Identifiability / strong-convexity-at-the-optimum condition (`main.tex` Assumption
`strong_conv`): `0 < μ` and for every `θ ∈ C`,
`⟪gF θ, θ - θstar⟫ ≥ F θ - F θstar + (μ / 2) * ‖θ - θstar‖ ^ 2`. -/
def IsStronglyConvexAtMin [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (F : E → ℝ) (gF : E → E) (θstar : E) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ θ ∈ C, F θ - F θstar + μ / 2 * ‖θ - θstar‖ ^ 2 ≤ ⟪gF θ, θ - θstar⟫

/-- Definitional formula for `IsStronglyConvexAtMin`. -/
theorem isStronglyConvexAtMin_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (F : E → ℝ) (gF : E → E) (θstar : E) (μ : ℝ) :
    IsStronglyConvexAtMin C F gF θstar μ =
      (0 < μ ∧ ∀ θ ∈ C, F θ - F θstar + μ / 2 * ‖θ - θstar‖ ^ 2 ≤ ⟪gF θ, θ - θstar⟫) := (rfl)

/-- Characterization of `IsStronglyConvexAtMin`. -/
@[simp, grind =]
theorem isStronglyConvexAtMin_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {F : E → ℝ} {gF : E → E} {θstar : E} {μ : ℝ} :
    IsStronglyConvexAtMin C F gF θstar μ ↔
      0 < μ ∧ ∀ θ ∈ C, F θ - F θstar + μ / 2 * ‖θ - θstar‖ ^ 2 ≤ ⟪gF θ, θ - θstar⟫ := (Iff.rfl)

/-- Any globally `μ`-strongly convex differentiable function (`0 < μ`) satisfies
`IsStronglyConvexAtMin` (`main.tex:276`). -/
theorem strongConvexOn_isStronglyConvexAtMin [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {F : E → ℝ} {gF : E → E} {θstar : E} {μ : ℝ} (hμ : 0 < μ)
    (hF : StrongConvexOn univ μ F) (hd : ∀ x : E, HasFDerivAt F (innerSL ℝ (gF x)) x) :
    IsStronglyConvexAtMin C F gF θstar μ := by
  refine isStronglyConvexAtMin_iff.mpr ⟨hμ, fun θ _ ↦ ?_⟩
  have h1 := hF.add_inner_add_half_le_of_hasFDerivAt (hd θ) θstar
  rw [norm_sub_rev θstar θ, show θstar - θ = -(θ - θstar) by abel, inner_neg_right] at h1
  linarith

end ProblemAssumptions

end Papers.arxiv_2210_12277
