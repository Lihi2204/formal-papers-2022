module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v1), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2209_10575.KktInvertibility
public import Papers.arxiv_2209_10575.LikelihoodDerivatives
public import Papers.arxiv_2209_10575.LogBarrier
public import Papers.arxiv_2209_10575.Model
public import Papers.arxiv_2209_10575.WeakConvexity

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2209_10575.BasicExistence
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Existence, Unique Inner Minimization, Value Function, and KKT Conditions for the Relaxed LME

Formalization under standard Lean axioms of the extended-real relaxed joint objective, level
compactness and global minimizer existence (Theorem 3), uniqueness and attainment of the strongly
convex inner subproblem, the solution mapping $\mathcal{S}_{\eta,\mu}$ and optimal value function
$u_{\eta,\mu}$, and KKT optimality characterization for relaxed diagonal-covariance linear
mixed-effects feature selection (Aravkin, Burke, Sholokhov, and Zheng, `arXiv:2209.10575v1`).

## Main declarations

- **Relaxed joint objective**: `relaxedJointObj`, `relaxedJointObj_def`, `relaxedJointObj_ne_bot`,
  `relaxedJointObj_eq_top_of_not_nonneg_right`, `relaxedJointObj_eq_coe_of_zero`,
  `relaxedJointObj_eq_coe_of_pos`, `lowerSemicontinuous_relaxedJointObj`.
- **Existence for the relaxed problem**: `isLevelCompact_relaxedJointObj`,
  `exists_finite_minOn_relaxedJointObj`, `exists_minOn_relaxedJointObj`.
- **Inner subproblem, solution map, and value function**: `isLevelCompact_relaxedInnerObj_left`,
  `existsUnique_isMinOn_relaxedInnerObj`, `relaxedSolMap`, `relaxedSolMap_def`,
  `isMinOn_relaxedSolMap`, `relaxedSolMap_eq_iff_isMinOn`, `relaxedSolMap_mem_nonnegCone`,
  `relaxedSolMap_pos_of_pos`, `relaxedInnerObj_relaxedSolMap_ne_top`,
  `relaxedInnerObj_relaxedSolMap_eq_coe`, `relaxedValueFun`, `relaxedValueFun_def`,
  `coe_relaxedValueFun_eq`, `coe_relaxedValueFun_le`, `relaxedValueFun_le_of_pos`,
  `relaxedValueFun_le_of_zero`.
- **KKT optimality and witness**: `relaxedSolMap_eq_iff_kkt`,
  `existsUnique_kktMultiplier_relaxedSolMap`, `kktMultiplier_relaxedSolMap_of_pos`,
  `exists_relaxedJointObj_witness`.

## Source correspondence

Read against `FS-Theory.tex` (`arXiv:2209.10575v1`):

- Section 3 (`\label{sec:relax}`, `\eqref{eq:relax2}`, `\eqref{eq:value_function_definition}`):
  `relaxedJointObj`, `relaxedValueFun`.
- Section 5.2 (`\label{thm:relaxed existence}`, `\eqref{eq:argmin for u}`):
  `isLevelCompact_relaxedJointObj`, `exists_finite_minOn_relaxedJointObj`,
  `exists_minOn_relaxedJointObj`, `isLevelCompact_relaxedInnerObj_left`,
  `existsUnique_isMinOn_relaxedInnerObj`, `relaxedSolMap`.
- Section 5.3 (`\label{lem:oc for u}`): `relaxedSolMap_eq_iff_kkt`,
  `existsUnique_kktMultiplier_relaxedSolMap`, `kktMultiplier_relaxedSolMap_of_pos`.

## Formalization notes

None (the proof of `isLevelCompact_relaxedJointObj` uses `exists_minOn_lmeNegLogLik` directly to
avoid the `(n + 1) / 2` spectral lower-bound prefactor erratum logged in
`Papers/arxiv-2209.10575/BasicExistence.lean`).
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped Topology ComplexOrder Matrix.Norms.L2Operator RealInnerProductSpace

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### Private Algebraic and Coercivity Helpers -/

private lemma sum_le_card_mul_norm_of_nonneg {q : ℕ} {γ : Euc q} (hγ : ∀ i, 0 ≤ γ i) :
    ∑ i, γ i ≤ (q : ℝ) * ‖γ‖ := by
  calc
    ∑ i : Fin q, γ i ≤ ∑ _i : Fin q, ‖γ‖ := Finset.sum_le_sum fun i _ ↦ by
      simpa [Real.norm_of_nonneg (hγ i)] using PiLp.norm_apply_le γ i
    _ = (q : ℝ) * ‖γ‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma norm_sq_le_prod_norm_sq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E × F) : ‖x‖ ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg ‖x.1‖]
  · rw [max_eq_left h]; linarith [sq_nonneg ‖x.2‖]

private lemma exists_lower_bound_of_isLevelCompact {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {R : E → EReal} (hR_bot : ∀ w, R w ≠ ⊥)
    (hR_lsc : LowerSemicontinuous R) (hR_lc : IsLevelCompact R) (hproper : ∃ w₀, R w₀ ≠ ⊤) :
    ∃ R₀ : ℝ, ∀ w : E, (R₀ : EReal) ≤ R w := by
  obtain ⟨w₀, hw₀_top⟩ := hproper
  let c₀ : ℝ := (R w₀).toReal
  let S₀ : Set E := {w | R w ≤ (c₀ : EReal)}
  have hw₀_mem : w₀ ∈ S₀ := show R w₀ ≤ (c₀ : EReal) from
    (EReal.coe_toReal hw₀_top (hR_bot w₀)).symm.le
  obtain ⟨w₁, hw₁_mem, hw₁_min⟩ := (hR_lsc.lowerSemicontinuousOn S₀).exists_isMinOn
    ⟨w₀, hw₀_mem⟩ (hR_lc.isCompact_sublevel c₀)
  have hw₁_top : R w₁ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top c₀) hw₁_mem
  refine ⟨(R w₁).toReal, fun w ↦ ?_⟩
  rw [EReal.coe_toReal hw₁_top (hR_bot w₁)]
  by_cases hw : w ∈ S₀
  · exact hw₁_min hw
  · have hlt : (c₀ : EReal) < R w := not_le.mp (show ¬ R w ≤ (c₀ : EReal) from hw)
    exact (show R w₁ ≤ (c₀ : EReal) from hw₁_mem).trans hlt.le

private lemma real_log_barrier_linear_lower_bound {q : ℕ} {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    {γ : Euc q} (hγ : ∀ j, 0 < γ j) :
    (q : ℝ) * (μ * (1 + Real.log a)) - a * ∑ j : Fin q, γ j ≤
      -μ * ∑ j : Fin q, Real.log (γ j / μ) := by
  have hterm : ∀ j : Fin q, μ * (1 + Real.log a) - a * γ j ≤ -(μ * Real.log (γ j / μ)) := by
    intro j
    have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha (hγ j)) hμ)
    have hdiv : γ j / μ = (a * γ j / μ) / a := by field_simp [ha.ne']
    have h1 : Real.log (γ j / μ) ≤ a * γ j / μ - 1 - Real.log a := by
      rw [hdiv, Real.log_div (div_pos (mul_pos ha (hγ j)) hμ).ne' ha.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hμ.le
    have hcancel : μ * (a * γ j / μ - 1 - Real.log a) = a * γ j - μ * (1 + Real.log a) := by
      field_simp [hμ.ne']
      ring
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  linarith

/-! ### Relaxed Joint Objective and Lower Semicontinuity -/

section RelaxedJointObjective

/-- Extended-real relaxed joint objective
$\mathcal{L}_{\eta,\mu}(x, w) + R(w) + \delta_{\mathcal{C}}(w)$ for $z = (x, w)$. -/
noncomputable def relaxedJointObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (R : Euc p × Euc q → EReal) (η μ : ℝ) (z : (Euc p × Euc q) × (Euc p × Euc q)) : EReal :=
  relaxedInnerObj n X Z Y Λ η μ z.1 z.2 + R z.2 +
    VariationalAnalysis.charIndicator (nonnegCone p q) z.2

/-- Definitional unfolding of `relaxedJointObj`. -/
theorem relaxedJointObj_def {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (R : Euc p × Euc q → EReal) (η μ : ℝ) (z : (Euc p × Euc q) × (Euc p × Euc q)) :
    relaxedJointObj n X Z Y Λ R η μ z =
      relaxedInnerObj n X Z Y Λ η μ z.1 z.2 + R z.2 +
        VariationalAnalysis.charIndicator (nonnegCone p q) z.2 := by rfl

/-- `relaxedJointObj` never takes the value `⊥` when `R` never takes `⊥`. -/
@[simp, grind .]
theorem relaxedJointObj_ne_bot {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {R : Euc p × Euc q → EReal} (hR_bot : ∀ w, R w ≠ ⊥) (η μ : ℝ)
    (z : (Euc p × Euc q) × (Euc p × Euc q)) :
    relaxedJointObj n X Z Y Λ R η μ z ≠ ⊥ := by
  rw [relaxedJointObj_def]
  exact EReal.add_ne_bot_iff.mpr
    ⟨EReal.add_ne_bot_iff.mpr ⟨relaxedInnerObj_ne_bot n X Z Y Λ η μ z.1 z.2, hR_bot z.2⟩,
      VariationalAnalysis.charIndicator_ne_bot _ _⟩

/-- When `z.2 ∉ nonnegCone p q` and `R z.2 ≠ ⊥`, `relaxedJointObj` equals `⊤`. -/
@[simp, grind =]
theorem relaxedJointObj_eq_top_of_not_nonneg_right {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {R : Euc p × Euc q → EReal} (hR_bot : ∀ w, R w ≠ ⊥) (η μ : ℝ)
    {z : (Euc p × Euc q) × (Euc p × Euc q)} (hz : z.2 ∉ nonnegCone p q) :
    relaxedJointObj n X Z Y Λ R η μ z = ⊤ := by
  rw [relaxedJointObj_def, VariationalAnalysis.charIndicator_of_notMem hz]
  exact EReal.add_top_of_ne_bot
    (EReal.add_ne_bot_iff.mpr ⟨relaxedInnerObj_ne_bot n X Z Y Λ η μ z.1 z.2, hR_bot z.2⟩)

/-- Evaluation of `relaxedJointObj` at `μ = 0` on `nonnegCone p q ×ˢ nonnegCone p q`. -/
@[simp, grind =]
theorem relaxedJointObj_eq_coe_of_zero {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {R : Euc p × Euc q → EReal} (η : ℝ) {z : (Euc p × Euc q) × (Euc p × Euc q)}
    (hz₁ : ∀ j, 0 ≤ z.1.2 j) (hz₂ : z.2 ∈ nonnegCone p q)
    (hR_bot : R z.2 ≠ ⊥) (hR_top : R z.2 ≠ ⊤) :
    relaxedJointObj n X Z Y Λ R η 0 z =
      ((lmeDiagNegLogLik n X Z Y Λ z.1.1 z.1.2 +
        couplingQuad η (z.1.1 - z.2.1) (z.1.2 - z.2.2) + (R z.2).toReal : ℝ) : EReal) := by
  rw [relaxedJointObj_def, relaxedInnerObj_eq_coe_of_zero n X Z Y Λ η z.2 hz₁,
    VariationalAnalysis.charIndicator_of_mem hz₂, add_zero]
  nth_rw 1 [← EReal.coe_toReal hR_top hR_bot]
  rw [← EReal.coe_add]

/-- Evaluation of `relaxedJointObj` at `0 < μ` when `0 < z.1.2` and `z.2 ∈ nonnegCone p q`. -/
@[simp, grind =]
theorem relaxedJointObj_eq_coe_of_pos {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {R : Euc p × Euc q → EReal} (η : ℝ) {μ : ℝ} (hμ : 0 < μ)
    {z : (Euc p × Euc q) × (Euc p × Euc q)} (hz₁ : ∀ j, 0 < z.1.2 j)
    (hz₂ : z.2 ∈ nonnegCone p q) (hR_bot : R z.2 ≠ ⊥) (hR_top : R z.2 ≠ ⊤) :
    relaxedJointObj n X Z Y Λ R η μ z =
      ((lmeDiagNegLogLik n X Z Y Λ z.1.1 z.1.2 +
        (-μ * ∑ j : Fin q, Real.log (z.1.2 j / μ)) +
        couplingQuad η (z.1.1 - z.2.1) (z.1.2 - z.2.2) + (R z.2).toReal : ℝ) : EReal) := by
  rw [relaxedJointObj_def, relaxedInnerObj_eq_coe_of_pos n X Z Y Λ η hμ z.2 hz₁,
    VariationalAnalysis.charIndicator_of_mem hz₂, add_zero]
  nth_rw 1 [← EReal.coe_toReal hR_top hR_bot]
  rw [← EReal.coe_add]

/-- Lower semicontinuity of `relaxedJointObj` on `(Euc p × Euc q) × (Euc p × Euc q)`. -/
theorem lowerSemicontinuous_relaxedJointObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R) (η : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    LowerSemicontinuous (relaxedJointObj n X Z Y Λ R η μ) := by
  have hL : LowerSemicontinuous (fun z : (Euc p × Euc q) × (Euc p × Euc q) ↦
      relaxedInnerObj n X Z Y Λ η μ z.1 z.2) :=
    lowerSemicontinuous_relaxedInnerObj n X Z Y Λ hΛ η hμ
  have hR : LowerSemicontinuous (fun z : (Euc p × Euc q) × (Euc p × Euc q) ↦ R z.2) :=
    hR_lsc.comp continuous_snd
  have hC : LowerSemicontinuous (fun z : (Euc p × Euc q) × (Euc p × Euc q) ↦
      VariationalAnalysis.charIndicator (nonnegCone p q) z.2) :=
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr
      (isClosed_nonnegCone p q)).comp continuous_snd
  have hLR : LowerSemicontinuous (fun z : (Euc p × Euc q) × (Euc p × Euc q) ↦
      relaxedInnerObj n X Z Y Λ η μ z.1 z.2 + R z.2) :=
    hL.add' hR fun z ↦ EReal.continuousAt_add (.inr (hR_bot z.2))
      (.inl (relaxedInnerObj_ne_bot n X Z Y Λ η μ z.1 z.2))
  have hLR_bot : ∀ z : (Euc p × Euc q) × (Euc p × Euc q),
      relaxedInnerObj n X Z Y Λ η μ z.1 z.2 + R z.2 ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.mpr ⟨relaxedInnerObj_ne_bot n X Z Y Λ η μ z.1 z.2, hR_bot z.2⟩
  rw [show relaxedJointObj n X Z Y Λ R η μ = fun z ↦
      (relaxedInnerObj n X Z Y Λ η μ z.1 z.2 + R z.2) +
        VariationalAnalysis.charIndicator (nonnegCone p q) z.2 by
    funext z; rw [relaxedJointObj_def]]
  exact hLR.add' hC fun z ↦
    EReal.continuousAt_add (.inr (VariationalAnalysis.charIndicator_ne_bot _ _))
      (.inl (hLR_bot z))

end RelaxedJointObjective

/-! ### Level Compactness and Global Minimizer Existence (Theorem 3) -/

section RelaxedJointExistence

/-- Level compactness of `relaxedJointObj` for `η > weakConvexityBarEta` and `0 ≤ μ`. -/
theorem isLevelCompact_relaxedJointObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R)) :
    IsLevelCompact (relaxedJointObj n X Z Y Λ R η μ) := by
  have hlsc := lowerSemicontinuous_relaxedJointObj n X Z Y Λ hΛ hR_bot hR_lsc η hμ
  refine ⟨fun c ↦ hlsc.isClosed_preimage (c : EReal), fun c ↦ ?_⟩
  have hη_pos : 0 < η :=
    (weakConvexityBarEta_nonneg n Z Λ fun i ↦ (hΛ i).isHermitian).trans_lt hη
  obtain ⟨wMin, -, hwMin⟩ := exists_minOn_lmeNegLogLik n X Z Y Λ hΛ
  set B : ℝ := lmeNegLogLik n X Z Y Λ wMin.1 wMin.2
  have hB_le : ∀ x : Euc p × Euc q, (∀ j, 0 ≤ x.2 j) → B ≤ lmeDiagNegLogLik n X Z Y Λ x.1 x.2 :=
    fun x hx ↦ by
      rw [lmeDiagNegLogLik_def]
      exact @hwMin (x.1, Matrix.diagonal x.2.ofLp) (Matrix.PosSemidef.diagonal hx)
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have hR_lc := hR_cond.1 rfl
    by_cases hproper : ∃ w₀, R w₀ ≠ ⊤
    · obtain ⟨R₀, hR₀_le⟩ := exists_lower_bound_of_isLevelCompact hR_bot hR_lsc hR_lc hproper
      obtain ⟨M₂, hM₂⟩ := (hR_lc.2 (c - B)).subset_closedBall 0
      let M₁ : ℝ := Real.sqrt (max 0 (2 * (c - B - R₀) / η))
      refine (Metric.isBounded_closedBall (x := (0 : (Euc p × Euc q) × (Euc p × Euc q)))
        (r := max (M₂ + M₁) M₂)).subset fun z hz ↦ ?_
      change relaxedJointObj n X Z Y Λ R η 0 z ≤ (c : EReal) at hz
      have hz₂_cone : z.2 ∈ nonnegCone p q := by
        by_contra hnot
        have htop : relaxedJointObj n X Z Y Λ R η 0 z = ⊤ :=
          relaxedJointObj_eq_top_of_not_nonneg_right n X Z Y Λ hR_bot η 0 hnot
        exact EReal.coe_ne_top c (top_le_iff.mp (htop ▸ hz))
      have hz_ne_top : relaxedJointObj n X Z Y Λ R η 0 z ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top c) hz
      have hz₁_nn : ∀ j, 0 ≤ z.1.2 j := by
        by_contra hnot
        apply hz_ne_top
        rw [relaxedJointObj_def, relaxedInnerObj_eq_top_of_zero n X Z Y Λ η z.2 hnot,
          EReal.top_add_of_ne_bot (hR_bot z.2),
          EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
      have hRz_top : R z.2 ≠ ⊤ := fun htop ↦ hz_ne_top <| by
        rw [relaxedJointObj_def, htop,
          EReal.add_top_of_ne_bot (relaxedInnerObj_ne_bot n X Z Y Λ η 0 z.1 z.2),
          EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
      rw [relaxedJointObj_eq_coe_of_zero n X Z Y Λ η hz₁_nn hz₂_cone (hR_bot z.2) hRz_top,
        EReal.coe_le_coe_iff] at hz
      have hR_sub : R z.2 ≤ ((c - B : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hRz_top (hR_bot z.2), EReal.coe_le_coe_iff]
        linarith [hB_le z.1 hz₁_nn, couplingQuad_nonneg hη_pos.le (z.1.1 - z.2.1) (z.1.2 - z.2.2)]
      have hz₂_bd : ‖z.2‖ ≤ M₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hM₂ hR_sub
      have hR₀_z : R₀ ≤ (R z.2).toReal := by
        have h := hR₀_le z.2
        rwa [← EReal.coe_toReal hRz_top (hR_bot z.2), EReal.coe_le_coe_iff] at h
      have hquad : (η / 2) * ‖z.1 - z.2‖ ^ 2 ≤ c - B - R₀ := by
        have h1 : (η / 2) * ‖z.1 - z.2‖ ^ 2 ≤ couplingQuad η (z.1.1 - z.2.1) (z.1.2 - z.2.2) := by
          rw [couplingQuad_def]
          exact mul_le_mul_of_nonneg_left (norm_sq_le_prod_norm_sq (z.1 - z.2))
            (div_nonneg hη_pos.le zero_le_two)
        linarith [hB_le z.1 hz₁_nn, hR₀_z]
      have hdiff_sq : ‖z.1 - z.2‖ ^ 2 ≤ max 0 (2 * (c - B - R₀) / η) := by
        have h1 : ‖z.1 - z.2‖ ^ 2 ≤ 2 * (c - B - R₀) / η := by
          rw [le_div_iff₀ hη_pos]; linarith
        exact h1.trans (le_max_right 0 _)
      have hdiff_bd : ‖z.1 - z.2‖ ≤ M₁ := Real.le_sqrt_of_sq_le hdiff_sq
      have hz₁_bd : ‖z.1‖ ≤ M₂ + M₁ := by
        calc ‖z.1‖ = ‖z.2 + (z.1 - z.2)‖ := by simp
          _ ≤ ‖z.2‖ + ‖z.1 - z.2‖ := norm_add_le _ _
          _ ≤ M₂ + M₁ := add_le_add hz₂_bd hdiff_bd
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (hz₁_bd.trans (le_max_left _ _)) (hz₂_bd.trans (le_max_right _ _))
    · push Not at hproper
      have hempty : {z : (Euc p × Euc q) × (Euc p × Euc q) |
          relaxedJointObj n X Z Y Λ R η 0 z ≤ (c : EReal)} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [relaxedJointObj_def, hproper z.2,
          EReal.add_top_of_ne_bot (relaxedInnerObj_ne_bot n X Z Y Λ η 0 z.1 z.2),
          EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
        exact EReal.coe_lt_top c
      rw [hempty]; exact Bornology.isBounded_empty
  · obtain ⟨α, hα, b, hR_lin⟩ := (hR_cond.2 hμ_pos).linear_lower_bound hR_bot hR_lsc
    let Q : ℝ := (q : ℝ) + 1
    have hQ_pos : 0 < Q := by positivity
    let a : ℝ := α / (2 * Q)
    have ha : 0 < a := div_pos hα (by positivity)
    let K₀ : ℝ := B + (q : ℝ) * (μ * (1 + Real.log a)) + b - α ^ 2 / (4 * η)
    let M₂ : ℝ := max 0 (2 * (c - K₀) / α)
    let Mdiff : ℝ := Real.sqrt (max 0 (4 * (c - K₀) / η))
    refine (Metric.isBounded_closedBall (x := (0 : (Euc p × Euc q) × (Euc p × Euc q)))
      (r := max (M₂ + Mdiff) M₂)).subset fun z hz ↦ ?_
    change relaxedJointObj n X Z Y Λ R η μ z ≤ (c : EReal) at hz
    have hz₂_cone : z.2 ∈ nonnegCone p q := by
      by_contra hnot
      exact EReal.coe_ne_top c
        (top_le_iff.mp (relaxedJointObj_eq_top_of_not_nonneg_right n X Z Y Λ hR_bot η μ hnot ▸ hz))
    have hz_ne_top : relaxedJointObj n X Z Y Λ R η μ z ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top c) hz
    have hz₁_pos : ∀ j, 0 < z.1.2 j := by
      by_contra hnot
      apply hz_ne_top
      rw [relaxedJointObj_def, relaxedInnerObj_eq_top_of_pos n X Z Y Λ η hμ_pos z.2 hnot,
        EReal.top_add_of_ne_bot (hR_bot z.2),
        EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
    have hRz_top : R z.2 ≠ ⊤ := fun htop ↦ hz_ne_top <| by
      rw [relaxedJointObj_def, htop,
        EReal.add_top_of_ne_bot (relaxedInnerObj_ne_bot n X Z Y Λ η μ z.1 z.2),
        EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
    rw [relaxedJointObj_eq_coe_of_pos n X Z Y Λ η hμ_pos hz₁_pos hz₂_cone (hR_bot z.2) hRz_top,
      EReal.coe_le_coe_iff] at hz
    have hRz_lin : α * ‖z.2‖ + b ≤ (R z.2).toReal := by
      have h := hR_lin z.2
      rwa [← EReal.coe_toReal hRz_top (hR_bot z.2), EReal.coe_le_coe_iff] at h
    have hsum_le : a * ∑ j : Fin q, z.1.2 j ≤ (α / 2) * (‖z.2‖ + ‖z.1 - z.2‖) := by
      have hnorm_sum : ∑ j : Fin q, z.1.2 j ≤ (q : ℝ) * (‖z.2‖ + ‖z.1 - z.2‖) := by
        have h1 := sum_le_card_mul_norm_of_nonneg fun j ↦ (hz₁_pos j).le
        have h2 : ‖z.1.2‖ ≤ ‖z.2‖ + ‖z.1 - z.2‖ := by
          have htri : ‖z.1‖ ≤ ‖z.2‖ + ‖z.1 - z.2‖ := by
            calc ‖z.1‖ = ‖z.2 + (z.1 - z.2)‖ := by simp
              _ ≤ ‖z.2‖ + ‖z.1 - z.2‖ := norm_add_le _ _
          exact (le_max_right ‖z.1.1‖ ‖z.1.2‖).trans htri
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q))
      have hq_le : (q : ℝ) * (‖z.2‖ + ‖z.1 - z.2‖) ≤ Q * (‖z.2‖ + ‖z.1 - z.2‖) :=
        mul_le_mul_of_nonneg_right (by dsimp [Q]; linarith) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left (hnorm_sum.trans hq_le) ha.le
      have hcancel : a * (Q * (‖z.2‖ + ‖z.1 - z.2‖)) = (α / 2) * (‖z.2‖ + ‖z.1 - z.2‖) := by
        dsimp [a]; field_simp [hQ_pos.ne']
      rwa [hcancel] at hmul
    have hbar_lb : (q : ℝ) * (μ * (1 + Real.log a)) - (α / 2) * (‖z.2‖ + ‖z.1 - z.2‖) ≤
        -μ * ∑ j : Fin q, Real.log (z.1.2 j / μ) := by
      linarith [real_log_barrier_linear_lower_bound hμ_pos ha hz₁_pos]
    have hquad_lb : (η / 2) * ‖z.1 - z.2‖ ^ 2 ≤ couplingQuad η (z.1.1 - z.2.1) (z.1.2 - z.2.2) := by
      rw [couplingQuad_def]
      exact mul_le_mul_of_nonneg_left (norm_sq_le_prod_norm_sq (z.1 - z.2))
        (div_nonneg hη_pos.le zero_le_two)
    have hsq_comp : -(α ^ 2 / (4 * η)) ≤ (η / 4) * ‖z.1 - z.2‖ ^ 2 - (α / 2) * ‖z.1 - z.2‖ := by
      have hpos : 0 ≤ (η / 4) * (‖z.1 - z.2‖ - α / η) ^ 2 := by positivity
      have hid : (η / 4) * (‖z.1 - z.2‖ - α / η) ^ 2 =
          (η / 4) * ‖z.1 - z.2‖ ^ 2 - (α / 2) * ‖z.1 - z.2‖ + α ^ 2 / (4 * η) := by
        field_simp [hη_pos.ne']; ring
      linarith
    have hmain : K₀ + (α / 2) * ‖z.2‖ + (η / 4) * ‖z.1 - z.2‖ ^ 2 ≤ c := by
      have hB := hB_le z.1 fun j ↦ (hz₁_pos j).le
      dsimp only [K₀]
      linarith
    have hz₂_bd : ‖z.2‖ ≤ M₂ := by
      have hdiff_nn : 0 ≤ (η / 4) * ‖z.1 - z.2‖ ^ 2 := by positivity
      have h1 : (α / 2) * ‖z.2‖ ≤ c - K₀ := by linarith
      have h2 : ‖z.2‖ ≤ 2 * (c - K₀) / α := by rw [le_div_iff₀ hα]; linarith
      exact h2.trans (le_max_right 0 _)
    have hdiff_bd : ‖z.1 - z.2‖ ≤ Mdiff := by
      have h1 : (η / 4) * ‖z.1 - z.2‖ ^ 2 ≤ c - K₀ := by
        linarith [mul_nonneg (half_pos hα).le (norm_nonneg z.2)]
      have h2 : ‖z.1 - z.2‖ ^ 2 ≤ max 0 (4 * (c - K₀) / η) :=
        ((le_div_iff₀ hη_pos).mpr (by linarith)).trans (le_max_right 0 _)
      exact Real.le_sqrt_of_sq_le h2
    have hz₁_bd : ‖z.1‖ ≤ M₂ + Mdiff := by
      calc ‖z.1‖ = ‖z.2 + (z.1 - z.2)‖ := by simp
        _ ≤ ‖z.2‖ + ‖z.1 - z.2‖ := norm_add_le _ _
        _ ≤ M₂ + Mdiff := add_le_add hz₂_bd hdiff_bd
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (hz₁_bd.trans (le_max_left _ _)) (hz₂_bd.trans (le_max_right _ _))

/-- Existence of a finite-valued global minimizer for `relaxedJointObj` when `R` is proper on
`nonnegCone p q`. -/
theorem exists_finite_minOn_relaxedJointObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (hR_proper : ∃ w ∈ nonnegCone p q, R w ≠ ⊤) :
    ∃ zStar, zStar.2 ∈ nonnegCone p q ∧ zStar.1 ∈ nonnegCone p q ∧
      (0 < μ → ∀ j, 0 < zStar.1.2 j) ∧ relaxedJointObj n X Z Y Λ R η μ zStar ≠ ⊤ ∧
      IsMinOn (relaxedJointObj n X Z Y Λ R η μ) Set.univ zStar := by
  obtain ⟨w₀, hw₀_cone, hw₀_top⟩ := hR_proper
  let z₀ : (Euc p × Euc q) × (Euc p × Euc q) := ((w₀.1, WithLp.toLp 2 fun _ ↦ 1), w₀)
  have hz₀_pos : ∀ j : Fin q, 0 < z₀.1.2 j := fun _ ↦ zero_lt_one
  let c₀ : ℝ :=
    lmeDiagNegLogLik n X Z Y Λ z₀.1.1 z₀.1.2 +
      (if 0 < μ then -μ * ∑ j : Fin q, Real.log (z₀.1.2 j / μ) else 0) +
      couplingQuad η (z₀.1.1 - z₀.2.1) (z₀.1.2 - z₀.2.2) + (R z₀.2).toReal
  have hz₀_val : relaxedJointObj n X Z Y Λ R η μ z₀ = (c₀ : EReal) := by
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · simp only [c₀, lt_irrefl, ↓reduceIte, add_zero]
      exact relaxedJointObj_eq_coe_of_zero n X Z Y Λ η (fun j ↦ (hz₀_pos j).le)
        hw₀_cone (hR_bot w₀) hw₀_top
    · simp only [c₀, hμ_pos, ↓reduceIte]
      exact relaxedJointObj_eq_coe_of_pos n X Z Y Λ η hμ_pos hz₀_pos
        hw₀_cone (hR_bot w₀) hw₀_top
  let S := {z | relaxedJointObj n X Z Y Λ R η μ z ≤ (c₀ : EReal)}
  have hlc := isLevelCompact_relaxedJointObj n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_cond
  have hlsc := lowerSemicontinuous_relaxedJointObj n X Z Y Λ hΛ hR_bot hR_lsc η hμ
  obtain ⟨zStar, hzStar_S, hzStar_minS⟩ := (hlsc.lowerSemicontinuousOn S).exists_isMinOn
    ⟨z₀, hz₀_val.le⟩ (hlc.isCompact_sublevel c₀)
  have hzStar_ne_top : relaxedJointObj n X Z Y Λ R η μ zStar ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top c₀) hzStar_S
  have hzStar_right : zStar.2 ∈ nonnegCone p q := by
    by_contra hnot
    exact hzStar_ne_top (relaxedJointObj_eq_top_of_not_nonneg_right n X Z Y Λ hR_bot η μ hnot)
  have hzStar_inner_ne_top : relaxedInnerObj n X Z Y Λ η μ zStar.1 zStar.2 ≠ ⊤ := fun htop ↦
    hzStar_ne_top <| by
      rw [relaxedJointObj_def, htop, EReal.top_add_of_ne_bot (hR_bot zStar.2),
        EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
  have hzStar_pos : 0 < μ → ∀ j, 0 < zStar.1.2 j := fun hμ_pos ↦ by
    by_contra hnot
    exact hzStar_inner_ne_top (relaxedInnerObj_eq_top_of_pos n X Z Y Λ η hμ_pos zStar.2 hnot)
  have hzStar_left : zStar.1 ∈ nonnegCone p q := by
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · by_contra hnot
      exact hzStar_inner_ne_top (relaxedInnerObj_eq_top_of_zero n X Z Y Λ η zStar.2 hnot)
    · exact fun j ↦ (hzStar_pos hμ_pos j).le
  have hzStar_univ : IsMinOn (relaxedJointObj n X Z Y Λ R η μ) Set.univ zStar := fun z _ ↦ by
    by_cases hz : z ∈ S
    · exact hzStar_minS hz
    · exact hzStar_S.trans (not_le.mp (show ¬ relaxedJointObj n X Z Y Λ R η μ z ≤ (c₀ : EReal)
        from hz)).le
  exact ⟨zStar, hzStar_right, hzStar_left, hzStar_pos, hzStar_ne_top, hzStar_univ⟩

/-- Unconditional existence of a global minimizer for `relaxedJointObj`. -/
theorem exists_minOn_relaxedJointObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R)) :
    ∃ zStar, zStar.2 ∈ nonnegCone p q ∧
      IsMinOn (relaxedJointObj n X Z Y Λ R η μ) Set.univ zStar := by
  by_cases hproper : ∃ w ∈ nonnegCone p q, R w ≠ ⊤
  · obtain ⟨zStar, hz_right, -, -, -, hmin⟩ :=
      exists_finite_minOn_relaxedJointObj n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_cond hproper
    exact ⟨zStar, hz_right, hmin⟩
  · push Not at hproper
    have hall_top : ∀ z, relaxedJointObj n X Z Y Λ R η μ z = ⊤ := fun z ↦ by
      by_cases hz : z.2 ∈ nonnegCone p q
      · rw [relaxedJointObj_def, hproper z.2 hz, VariationalAnalysis.charIndicator_of_mem hz,
          add_zero, EReal.add_top_of_ne_bot (relaxedInnerObj_ne_bot n X Z Y Λ η μ z.1 z.2)]
      · exact relaxedJointObj_eq_top_of_not_nonneg_right n X Z Y Λ hR_bot η μ hz
    exact ⟨((0, 0), (0, 0)), fun _ ↦ le_rfl, fun _ _ ↦ by simp [hall_top]⟩

end RelaxedJointExistence

/-! ### Inner Subproblem Unique Minimizer, `relaxedSolMap`, and `relaxedValueFun` -/

section InnerSubproblemAndValueFun

/-- Level compactness of `x ↦ relaxedInnerObj n X Z Y Λ η μ x w` for fixed `w`. -/
theorem isLevelCompact_relaxedInnerObj_left {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    IsLevelCompact (fun x : Euc p × Euc q ↦ relaxedInnerObj n X Z Y Λ η μ x w) := by
  have hlsc : LowerSemicontinuous (fun x : Euc p × Euc q ↦ relaxedInnerObj n X Z Y Λ η μ x w) :=
    (lowerSemicontinuous_relaxedInnerObj n X Z Y Λ hΛ η hμ).comp
      (continuous_id.prodMk continuous_const)
  refine ⟨fun c ↦ hlsc.isClosed_preimage (c : EReal), fun c ↦ ?_⟩
  have hη_pos : 0 < η :=
    (weakConvexityBarEta_nonneg n Z Λ fun i ↦ (hΛ i).isHermitian).trans_lt hη
  obtain ⟨wMin, -, hwMin⟩ := exists_minOn_lmeNegLogLik n X Z Y Λ hΛ
  set B : ℝ := lmeNegLogLik n X Z Y Λ wMin.1 wMin.2
  have hB_le : ∀ x : Euc p × Euc q, (∀ j, 0 ≤ x.2 j) → B ≤ lmeDiagNegLogLik n X Z Y Λ x.1 x.2 :=
    fun x hx ↦ by
      rw [lmeDiagNegLogLik_def]
      exact @hwMin (x.1, Matrix.diagonal x.2.ofLp) (Matrix.PosSemidef.diagonal hx)
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · let M : ℝ := ‖w‖ + Real.sqrt (max 0 (2 * (c - B) / η))
    refine (Metric.isBounded_closedBall (x := (0 : Euc p × Euc q)) (r := M)).subset fun x hx ↦ ?_
    change relaxedInnerObj n X Z Y Λ η 0 x w ≤ (c : EReal) at hx
    have hx_nn : ∀ j, 0 ≤ x.2 j := by
      by_contra hnot
      exact EReal.coe_ne_top c
        (top_le_iff.mp (relaxedInnerObj_eq_top_of_zero n X Z Y Λ η w hnot ▸ hx))
    rw [relaxedInnerObj_eq_coe_of_zero n X Z Y Λ η w hx_nn, EReal.coe_le_coe_iff] at hx
    have hquad : (η / 2) * ‖x - w‖ ^ 2 ≤ couplingQuad η (x.1 - w.1) (x.2 - w.2) := by
      rw [couplingQuad_def]
      exact mul_le_mul_of_nonneg_left (norm_sq_le_prod_norm_sq (x - w))
        (div_nonneg hη_pos.le zero_le_two)
    have hdiff_sq : ‖x - w‖ ^ 2 ≤ max 0 (2 * (c - B) / η) := by
      have h1 : (η / 2) * ‖x - w‖ ^ 2 ≤ c - B := by linarith [hB_le x hx_nn]
      exact ((le_div_iff₀ hη_pos).mpr (by linarith)).trans (le_max_right 0 _)
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x‖ = ‖w + (x - w)‖ := by simp
      _ ≤ ‖w‖ + ‖x - w‖ := norm_add_le _ _
      _ ≤ M := add_le_add le_rfl (Real.le_sqrt_of_sq_le hdiff_sq)
  · let K₀ : ℝ := B + (q : ℝ) * μ - (q : ℝ) * ‖w‖ - (q : ℝ) ^ 2 / η
    let M : ℝ := ‖w‖ + Real.sqrt (max 0 (4 * (c - K₀) / η))
    refine (Metric.isBounded_closedBall (x := (0 : Euc p × Euc q)) (r := M)).subset fun x hx ↦ ?_
    change relaxedInnerObj n X Z Y Λ η μ x w ≤ (c : EReal) at hx
    have hx_pos : ∀ j, 0 < x.2 j := by
      by_contra hnot
      exact EReal.coe_ne_top c
        (top_le_iff.mp (relaxedInnerObj_eq_top_of_pos n X Z Y Λ η hμ_pos w hnot ▸ hx))
    rw [relaxedInnerObj_eq_coe_of_pos n X Z Y Λ η hμ_pos w hx_pos, EReal.coe_le_coe_iff] at hx
    have hlog_sum : (q : ℝ) * μ - (q : ℝ) * (‖w‖ + ‖x - w‖) ≤
        -μ * ∑ j : Fin q, Real.log (x.2 j / μ) := by
      have hlb := real_log_barrier_linear_lower_bound hμ_pos one_pos hx_pos
      rw [Real.log_one, add_zero, mul_one, one_mul] at hlb
      have hnorm : ∑ j : Fin q, x.2 j ≤ (q : ℝ) * (‖w‖ + ‖x - w‖) := by
        have h1 := sum_le_card_mul_norm_of_nonneg fun j ↦ (hx_pos j).le
        have h2 : ‖x.2‖ ≤ ‖w‖ + ‖x - w‖ := by
          have htri : ‖x‖ ≤ ‖w‖ + ‖x - w‖ := by
            calc ‖x‖ = ‖w + (x - w)‖ := by simp
              _ ≤ ‖w‖ + ‖x - w‖ := norm_add_le _ _
          exact (le_max_right ‖x.1‖ ‖x.2‖).trans htri
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q))
      linarith
    have hquad : (η / 2) * ‖x - w‖ ^ 2 ≤ couplingQuad η (x.1 - w.1) (x.2 - w.2) := by
      rw [couplingQuad_def]
      exact mul_le_mul_of_nonneg_left (norm_sq_le_prod_norm_sq (x - w))
        (div_nonneg hη_pos.le zero_le_two)
    have hsq_comp : -((q : ℝ) ^ 2 / η) ≤ (η / 4) * ‖x - w‖ ^ 2 - (q : ℝ) * ‖x - w‖ := by
      have hpos : 0 ≤ (η / 4) * (‖x - w‖ - 2 * (q : ℝ) / η) ^ 2 := by positivity
      have hid : (η / 4) * (‖x - w‖ - 2 * (q : ℝ) / η) ^ 2 =
          (η / 4) * ‖x - w‖ ^ 2 - (q : ℝ) * ‖x - w‖ + (q : ℝ) ^ 2 / η := by
        field_simp [hη_pos.ne']; ring
      linarith
    have hdiff_sq : ‖x - w‖ ^ 2 ≤ max 0 (4 * (c - K₀) / η) := by
      have hB := hB_le x fun j ↦ (hx_pos j).le
      have h1 : (η / 4) * ‖x - w‖ ^ 2 ≤ c - K₀ := by dsimp only [K₀]; linarith
      exact ((le_div_iff₀ hη_pos).mpr (by linarith)).trans (le_max_right 0 _)
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x‖ = ‖w + (x - w)‖ := by simp
      _ ≤ ‖w‖ + ‖x - w‖ := norm_add_le _ _
      _ ≤ M := add_le_add le_rfl (Real.le_sqrt_of_sq_le hdiff_sq)

/-- Existence and uniqueness of the global minimizer of `u ↦ relaxedInnerObj n X Z Y Λ η μ u w`
for `η > weakConvexityBarEta` and `0 ≤ μ`. -/
theorem existsUnique_isMinOn_relaxedInnerObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    ∃! x : Euc p × Euc q, IsMinOn (fun u ↦ relaxedInnerObj n X Z Y Λ η μ u w) Set.univ x := by
  let x₀ : Euc p × Euc q := (w.1, WithLp.toLp 2 fun _ ↦ 1)
  have hx₀_pos : ∀ j : Fin q, 0 < x₀.2 j := fun _ ↦ zero_lt_one
  let c₀ : ℝ :=
    lmeDiagNegLogLik n X Z Y Λ x₀.1 x₀.2 +
      (if 0 < μ then -μ * ∑ j : Fin q, Real.log (x₀.2 j / μ) else 0) +
      couplingQuad η (x₀.1 - w.1) (x₀.2 - w.2)
  have hx₀_val : relaxedInnerObj n X Z Y Λ η μ x₀ w = (c₀ : EReal) := by
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · simp only [c₀, lt_irrefl, ↓reduceIte, add_zero]
      exact relaxedInnerObj_eq_coe_of_zero n X Z Y Λ η w fun j ↦ (hx₀_pos j).le
    · simp only [c₀, hμ_pos, ↓reduceIte]
      exact relaxedInnerObj_eq_coe_of_pos n X Z Y Λ η hμ_pos w hx₀_pos
  let S := {u : Euc p × Euc q | relaxedInnerObj n X Z Y Λ η μ u w ≤ (c₀ : EReal)}
  have hlc := isLevelCompact_relaxedInnerObj_left n X Z Y Λ hΛ hη hμ w
  have hlsc : LowerSemicontinuous (fun u ↦ relaxedInnerObj n X Z Y Λ η μ u w) :=
    (lowerSemicontinuous_relaxedInnerObj n X Z Y Λ hΛ η hμ).comp
      (continuous_id.prodMk continuous_const)
  obtain ⟨xStar, hxStar_S, hxStar_minS⟩ := (hlsc.lowerSemicontinuousOn S).exists_isMinOn
    ⟨x₀, hx₀_val.le⟩ (hlc.isCompact_sublevel c₀)
  have hxStar_univ : IsMinOn (fun u ↦ relaxedInnerObj n X Z Y Λ η μ u w) Set.univ xStar :=
    fun u _ ↦ by
      by_cases hu : u ∈ S
      · exact hxStar_minS hu
      · exact hxStar_S.trans (not_le.mp (show ¬ relaxedInnerObj n X Z Y Λ η μ u w ≤ (c₀ : EReal)
          from hu)).le
  refine ⟨xStar, hxStar_univ, fun y hy ↦ ?_⟩
  by_contra hy_ne
  have heq_val : relaxedInnerObj n X Z Y Λ η μ y w = relaxedInnerObj n X Z Y Λ η μ xStar w :=
    le_antisymm (hy (Set.mem_univ xStar)) (hxStar_univ (Set.mem_univ y))
  have hx_ne_top : relaxedInnerObj n X Z Y Λ η μ xStar w ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top c₀) (hxStar_univ (Set.mem_univ x₀) |>.trans hx₀_val.le)
  have hy_ne_top : relaxedInnerObj n X Z Y Λ η μ y w ≠ ⊤ := heq_val ▸ hx_ne_top
  let r : ℝ := (relaxedInnerObj n X Z Y Λ η μ xStar w).toReal
  have hr_x : relaxedInnerObj n X Z Y Λ η μ xStar w = (r : EReal) :=
    (EReal.coe_toReal hx_ne_top (relaxedInnerObj_ne_bot n X Z Y Λ η μ xStar w)).symm
  have hr_y : relaxedInnerObj n X Z Y Λ η μ y w = (r : EReal) := heq_val.trans hr_x
  let g : Euc p × Euc q → ℝ := fun u ↦
    lmeDiagNegLogLik n X Z Y Λ u.1 u.2 + couplingQuad η (u.1 - w.1) (u.2 - w.2)
  have hsplit : ∀ u : Euc p × Euc q,
      relaxedInnerObj n X Z Y Λ η μ u w = (g u : EReal) + logBarrier q μ u.2 := fun u ↦ by
    rw [relaxedInnerObj_def, add_assoc, add_comm (logBarrier q μ u.2), ← add_assoc, ← EReal.coe_add]
  have hx_cone : xStar ∈ nonnegCone p q := by
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · by_contra hnot; exact hx_ne_top (relaxedInnerObj_eq_top_of_zero n X Z Y Λ η w hnot)
    · have hpos : ∀ j, 0 < xStar.2 j := by
        by_contra hnot; exact hx_ne_top (relaxedInnerObj_eq_top_of_pos n X Z Y Λ η hμ_pos w hnot)
      exact fun j ↦ (hpos j).le
  have hy_cone : y ∈ nonnegCone p q := by
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · by_contra hnot; exact hy_ne_top (relaxedInnerObj_eq_top_of_zero n X Z Y Λ η w hnot)
    · have hpos : ∀ j, 0 < y.2 j := by
        by_contra hnot; exact hy_ne_top (relaxedInnerObj_eq_top_of_pos n X Z Y Λ η hμ_pos w hnot)
      exact fun j ↦ (hpos j).le
  have hx_bar_top : logBarrier q μ xStar.2 ≠ ⊤ := fun htop ↦ hx_ne_top <| by
    rw [hsplit xStar, htop, EReal.coe_add_top]
  have hy_bar_top : logBarrier q μ y.2 ≠ ⊤ := fun htop ↦ hy_ne_top <| by
    rw [hsplit y, htop, EReal.coe_add_top]
  have hx_bar_eq : logBarrier q μ xStar.2 = ((r - g xStar : ℝ) : EReal) := by
    have h1 := hr_x
    rw [hsplit xStar, ← EReal.coe_toReal hx_bar_top (logBarrier_ne_bot q μ xStar.2),
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
    rw [← EReal.coe_toReal hx_bar_top (logBarrier_ne_bot q μ xStar.2), EReal.coe_eq_coe_iff]
    linarith
  have hy_bar_eq : logBarrier q μ y.2 = ((r - g y : ℝ) : EReal) := by
    have h1 := hr_y
    rw [hsplit y, ← EReal.coe_toReal hy_bar_top (logBarrier_ne_bot q μ y.2),
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
    rw [← EReal.coe_toReal hy_bar_top (logBarrier_ne_bot q μ y.2), EReal.coe_eq_coe_iff]
    linarith
  let mid : Euc p × Euc q := (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y
  have hbar_mid : logBarrier q μ mid.2 ≤
      (((1 / 2 : ℝ) * (r - g xStar) + (1 / 2 : ℝ) * (r - g y) : ℝ) : EReal) := by
    have hconv := convex_epigraph_logBarrier (q := q) hμ
      (x := (xStar.2, r - g xStar)) (y := (y.2, r - g y))
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      hx_bar_eq.le hy_bar_eq.le (by norm_num) (by norm_num) (by norm_num)
    simpa [mid] using hconv
  have hsc : (fun z : WithLp 2 (Euc p × Euc q) ↦
      lmeDiagNegLogLik n X Z Y Λ (WithLp.ofLp z).1 (WithLp.ofLp z).2 +
        couplingQuad η ((WithLp.ofLp z).1 - w.1) ((WithLp.ofLp z).2 - w.2))
      ((1 / 2 : ℝ) • WithLp.toLp 2 xStar + (1 / 2 : ℝ) • WithLp.toLp 2 y) <
      (1 / 2 : ℝ) * (lmeDiagNegLogLik n X Z Y Λ xStar.1 xStar.2 +
        couplingQuad η (xStar.1 - w.1) (xStar.2 - w.2)) +
      (1 / 2 : ℝ) * (lmeDiagNegLogLik n X Z Y Λ y.1 y.2 +
        couplingQuad η (y.1 - w.1) (y.2 - w.2)) :=
    (strictConvexOn_lmeDiagNegLogLik_add_couplingQuad n X Z Y Λ hΛ hη w).2
      hx_cone hy_cone (fun h ↦ hy_ne (congrArg WithLp.ofLp h).symm)
      (by norm_num) (by norm_num) (by norm_num)
  have hg_mid : g mid < (1 / 2 : ℝ) * g xStar + (1 / 2 : ℝ) * g y := by
    simpa [g, mid, smul_eq_mul] using hsc
  have hmid_lt : relaxedInnerObj n X Z Y Λ η μ mid w < (r : EReal) := by
    rw [hsplit mid]
    calc (g mid : EReal) + logBarrier q μ mid.2
        ≤ (g mid : EReal) +
            (((1 / 2 : ℝ) * (r - g xStar) + (1 / 2 : ℝ) * (r - g y) : ℝ) : EReal) :=
          add_le_add le_rfl hbar_mid
      _ = ((g mid + ((1 / 2 : ℝ) * (r - g xStar) + (1 / 2 : ℝ) * (r - g y)) : ℝ) : EReal) := by
          simp only [g, ← EReal.coe_add]
      _ < (r : EReal) := by rw [EReal.coe_lt_coe_iff]; linarith
  exact not_le.mpr hmid_lt (hr_x ▸ hxStar_univ (Set.mem_univ mid))

/-- Unique solution map $\mathcal{S}_{\eta,\mu}(w) = \mathrm{argmin}_u
\mathcal{L}_{\eta,\mu}(u, w)$ for the relaxed inner subproblem. -/
noncomputable def relaxedSolMap {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η μ : ℝ) (w : Euc p × Euc q) : Euc p × Euc q := by
  classical exact
    if h : ∃ x : Euc p × Euc q,
        IsMinOn (fun u ↦ relaxedInnerObj n X Z Y Λ η μ u w) Set.univ x then
      h.choose
    else (0, 0)

/-- Definitional unfolding of `relaxedSolMap`. -/
theorem relaxedSolMap_def {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η μ : ℝ) (w : Euc p × Euc q) :
    relaxedSolMap n X Z Y Λ η μ w =
      @dite _ (∃ x : Euc p × Euc q,
          IsMinOn (fun u ↦ relaxedInnerObj n X Z Y Λ η μ u w) Set.univ x)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ (0, 0)) := by
  rfl

/-- `relaxedSolMap n X Z Y Λ η μ w` minimizes `u ↦ relaxedInnerObj n X Z Y Λ η μ u w` on
`Set.univ`. -/
theorem isMinOn_relaxedSolMap {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    IsMinOn (fun u ↦ relaxedInnerObj n X Z Y Λ η μ u w) Set.univ
      (relaxedSolMap n X Z Y Λ η μ w) := by
  have hex : ∃ x : Euc p × Euc q,
      IsMinOn (fun u ↦ relaxedInnerObj n X Z Y Λ η μ u w) Set.univ x :=
    (existsUnique_isMinOn_relaxedInnerObj n X Z Y Λ hΛ hη hμ w).exists
  rw [relaxedSolMap_def]
  split
  · next h => exact h.choose_spec
  · next h => exact absurd hex h

/-- Characterization `relaxedSolMap ... w = x ↔ IsMinOn ... Set.univ x`. -/
theorem relaxedSolMap_eq_iff_isMinOn {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w x : Euc p × Euc q) :
    relaxedSolMap n X Z Y Λ η μ w = x ↔
      IsMinOn (fun u ↦ relaxedInnerObj n X Z Y Λ η μ u w) Set.univ x := by
  refine ⟨fun h ↦ h ▸ isMinOn_relaxedSolMap n X Z Y Λ hΛ hη hμ w, fun hx ↦ ?_⟩
  exact (existsUnique_isMinOn_relaxedInnerObj n X Z Y Λ hΛ hη hμ w).unique
    (isMinOn_relaxedSolMap n X Z Y Λ hΛ hη hμ w) hx

/-- `relaxedInnerObj` at `relaxedSolMap` never takes the value `⊤`. -/
theorem relaxedInnerObj_relaxedSolMap_ne_top {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    relaxedInnerObj n X Z Y Λ η μ (relaxedSolMap n X Z Y Λ η μ w) w ≠ ⊤ := by
  let x₀ : Euc p × Euc q := (w.1, WithLp.toLp 2 fun _ ↦ 1)
  have hx₀_nn : ∀ j : Fin q, 0 ≤ x₀.2 j := fun _ ↦ zero_le_one
  have hx₀_pos : ∀ j : Fin q, 0 < x₀.2 j := fun _ ↦ zero_lt_one
  have hle : relaxedInnerObj n X Z Y Λ η μ (relaxedSolMap n X Z Y Λ η μ w) w ≤
      relaxedInnerObj n X Z Y Λ η μ x₀ w :=
    isMinOn_relaxedSolMap n X Z Y Λ hΛ hη hμ w (Set.mem_univ x₀)
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [relaxedInnerObj_eq_coe_of_zero n X Z Y Λ η w hx₀_nn] at hle
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  · rw [relaxedInnerObj_eq_coe_of_pos n X Z Y Λ η hμ_pos w hx₀_pos] at hle
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- `relaxedSolMap` always lands in the nonnegative orthant cone `nonnegCone p q`. -/
theorem relaxedSolMap_mem_nonnegCone {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    relaxedSolMap n X Z Y Λ η μ w ∈ nonnegCone p q := by
  have hnt := relaxedInnerObj_relaxedSolMap_ne_top n X Z Y Λ hΛ hη hμ w
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · by_contra hnot
    exact hnt (relaxedInnerObj_eq_top_of_zero n X Z Y Λ η w hnot)
  · have hpos : ∀ j, 0 < (relaxedSolMap n X Z Y Λ η μ w).2 j := by
      by_contra hnot
      exact hnt (relaxedInnerObj_eq_top_of_pos n X Z Y Λ η hμ_pos w hnot)
    exact fun j ↦ (hpos j).le

/-- When `0 < μ`, the `γ`-coordinates of `relaxedSolMap` are strictly positive. -/
theorem relaxedSolMap_pos_of_pos {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 < μ) (w : Euc p × Euc q) :
    ∀ j : Fin q, 0 < (relaxedSolMap n X Z Y Λ η μ w).2 j := by
  by_contra hnot
  exact relaxedInnerObj_relaxedSolMap_ne_top n X Z Y Λ hΛ hη hμ.le w
    (relaxedInnerObj_eq_top_of_pos n X Z Y Λ η hμ w hnot)

/-- Real coercion identity for `relaxedInnerObj` evaluated at `relaxedSolMap`. -/
theorem relaxedInnerObj_relaxedSolMap_eq_coe {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    relaxedInnerObj n X Z Y Λ η μ (relaxedSolMap n X Z Y Λ η μ w) w =
      ((relaxedInnerObj n X Z Y Λ η μ (relaxedSolMap n X Z Y Λ η μ w) w).toReal : EReal) :=
  (EReal.coe_toReal (relaxedInnerObj_relaxedSolMap_ne_top n X Z Y Λ hΛ hη hμ w)
    (relaxedInnerObj_ne_bot n X Z Y Λ η μ _ w)).symm

/-- Optimal value function $u_{\eta,\mu}(w) = \min_x \mathcal{L}_{\eta,\mu}(x, w)$. -/
noncomputable def relaxedValueFun {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η μ : ℝ) (w : Euc p × Euc q) : ℝ :=
  (relaxedInnerObj n X Z Y Λ η μ (relaxedSolMap n X Z Y Λ η μ w) w).toReal

/-- Definitional unfolding of `relaxedValueFun`. -/
theorem relaxedValueFun_def {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η μ : ℝ) (w : Euc p × Euc q) :
    relaxedValueFun n X Z Y Λ η μ w =
      (relaxedInnerObj n X Z Y Λ η μ (relaxedSolMap n X Z Y Λ η μ w) w).toReal := by rfl

/-- Coercion of `relaxedValueFun` back to `EReal` recovers `relaxedInnerObj` at `relaxedSolMap`. -/
theorem coe_relaxedValueFun_eq {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    (relaxedValueFun n X Z Y Λ η μ w : EReal) =
      relaxedInnerObj n X Z Y Λ η μ (relaxedSolMap n X Z Y Λ η μ w) w := by
  rw [relaxedValueFun_def]
  exact (relaxedInnerObj_relaxedSolMap_eq_coe n X Z Y Λ hΛ hη hμ w).symm

/-- `relaxedValueFun` provides the global lower bound over all `u : Euc p × Euc q`. -/
theorem coe_relaxedValueFun_le {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w u : Euc p × Euc q) :
    (relaxedValueFun n X Z Y Λ η μ w : EReal) ≤ relaxedInnerObj n X Z Y Λ η μ u w := by
  rw [coe_relaxedValueFun_eq n X Z Y Λ hΛ hη hμ w]
  exact isMinOn_relaxedSolMap n X Z Y Λ hΛ hη hμ w (Set.mem_univ u)

/-- Real optimality inequality for `relaxedValueFun` when `0 < μ` and `∀ j, 0 < u.2 j`. -/
theorem relaxedValueFun_le_of_pos {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 < μ) (w : Euc p × Euc q) {u : Euc p × Euc q} (hu : ∀ j, 0 < u.2 j) :
    relaxedValueFun n X Z Y Λ η μ w ≤
      lmeDiagNegLogLik n X Z Y Λ u.1 u.2 + (-μ * ∑ j : Fin q, Real.log (u.2 j / μ)) +
        couplingQuad η (u.1 - w.1) (u.2 - w.2) := by
  rw [← EReal.coe_le_coe_iff, ← relaxedInnerObj_eq_coe_of_pos n X Z Y Λ η hμ w hu]
  exact coe_relaxedValueFun_le n X Z Y Λ hΛ hη hμ.le w u

/-- Real optimality inequality for `relaxedValueFun` when `μ = 0` and `u ∈ nonnegCone p q`. -/
theorem relaxedValueFun_le_of_zero {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (w : Euc p × Euc q) {u : Euc p × Euc q} (hu : u ∈ nonnegCone p q) :
    relaxedValueFun n X Z Y Λ η 0 w ≤
      lmeDiagNegLogLik n X Z Y Λ u.1 u.2 + couplingQuad η (u.1 - w.1) (u.2 - w.2) := by
  rw [← EReal.coe_le_coe_iff, ← relaxedInnerObj_eq_coe_of_zero n X Z Y Λ η w hu]
  exact coe_relaxedValueFun_le n X Z Y Λ hΛ hη le_rfl w u

end InnerSubproblemAndValueFun

/-! ### KKT Optimality Conditions and Non-Vacuity Witness -/

section KktAndWitness

/-- KKT optimality characterization for `relaxedSolMap`: `(β₀, γ₀) = relaxedSolMap ... w` if and
only if `0 ≤ γ₀` componentwise and there exists `v₀ ≥ 0` solving `kktSystemMap ... = 0`. -/
theorem relaxedSolMap_eq_iff_kkt {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (β₀ : Euc p) (γ₀ : Euc q) (w : Euc p × Euc q) :
    relaxedSolMap n X Z Y Λ η μ w = (β₀, γ₀) ↔
      (∀ i, 0 ≤ γ₀ i) ∧ ∃ v₀ : Euc q, (∀ i, 0 ≤ v₀ i) ∧
        kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
          (gradGammaLmeNegLogLik n X Z Y Λ) η μ (β₀, γ₀, v₀) w = 0 := by
  have hgrad : ∀ x ∈ nonnegCone p q,
      HasFDerivAt (fun u : Euc p × Euc q ↦ lmeDiagNegLogLik n X Z Y Λ u.1 u.2)
        ((innerSL ℝ (gradBetaLmeNegLogLik n X Z Y Λ x.1 x.2)).comp
            (ContinuousLinearMap.fst ℝ (Euc p) (Euc q)) +
          (innerSL ℝ (gradGammaLmeNegLogLik n X Z Y Λ x.1 x.2)).comp
            (ContinuousLinearMap.snd ℝ (Euc p) (Euc q))) x := fun x hx ↦ by
    refine (hasFDerivAt_lmeDiagNegLogLik n X Z Y Λ
      (nonnegCone_subset_lmePosDefDomain n Z Λ hΛ hx)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨d₁, d₂⟩ ↦ by simp
  have hconv : ConvexOn ℝ (nonnegCone p q)
      (fun x : Euc p × Euc q ↦
        lmeDiagNegLogLik n X Z Y Λ x.1 x.2 + couplingQuad η (x.1 - w.1) (x.2 - w.2)) :=
    ⟨convex_nonnegCone p q, fun x hx y hy a b ha hb hab ↦
      (convexOn_lmeDiagNegLogLik_add_couplingQuad n X Z Y Λ hΛ hη.le w).2
        (x := WithLp.toLp 2 x) hx (y := WithLp.toLp 2 y) hy ha hb hab⟩
  have hkkt := isMin_relaxedInner_iff_kkt hμ β₀ γ₀ w hgrad hconv
  have hlhs : ((lmeDiagNegLogLik n X Z Y Λ β₀ γ₀ : ℝ) : EReal) + logBarrier q μ γ₀ +
      ((couplingQuad η (β₀ - w.1) (γ₀ - w.2) : ℝ) : EReal) =
      relaxedInnerObj n X Z Y Λ η μ (β₀, γ₀) w :=
    (relaxedInnerObj_def n X Z Y Λ η μ (β₀, γ₀) w).symm
  simp_rw [← relaxedInnerObj_def, hlhs] at hkkt
  rw [relaxedSolMap_eq_iff_isMinOn n X Z Y Λ hΛ hη hμ w (β₀, γ₀), isMinOn_univ_iff]
  exact hkkt

/-- Existence and uniqueness of the nonnegative KKT multiplier at `relaxedSolMap`. -/
theorem existsUnique_kktMultiplier_relaxedSolMap {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    ∃! v : Euc q, (∀ i, 0 ≤ v i) ∧
      kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
        (gradGammaLmeNegLogLik n X Z Y Λ) η μ
        ((relaxedSolMap n X Z Y Λ η μ w).1, (relaxedSolMap n X Z Y Λ η μ w).2, v) w = 0 := by
  obtain ⟨-, v₀, hv₀, hG₀⟩ :=
    (relaxedSolMap_eq_iff_kkt n X Z Y Λ hΛ hη hμ _ _ w).mp Prod.mk.eta.symm
  exact ⟨v₀, ⟨hv₀, hG₀⟩, fun v ⟨_, hG⟩ ↦ kktMultiplier_unique hG hG₀⟩

/-- Explicit KKT multiplier formula `v i = μ / γ i` when `0 < μ`. -/
theorem kktMultiplier_relaxedSolMap_of_pos {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 < μ) (w : Euc p × Euc q) {v : Euc q}
    (hG : kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
      (gradGammaLmeNegLogLik n X Z Y Λ) η μ
      ((relaxedSolMap n X Z Y Λ η μ w).1, (relaxedSolMap n X Z Y Λ η μ w).2, v) w = 0) :
    ∀ i : Fin q, v i = μ / (relaxedSolMap n X Z Y Λ η μ w).2 i := by
  have hpos := relaxedSolMap_pos_of_pos n X Z Y Λ hΛ hη hμ w
  have hcompl := (kktSystemMap_eq_zero_iff (gradBetaLmeNegLogLik n X Z Y Λ)
    (gradGammaLmeNegLogLik n X Z Y Λ) η μ _ w.1 _ v w.2).mp hG |>.2.2
  exact fun i ↦ eq_div_of_mul_eq (hpos i).ne' (hcompl i)

private lemma minEigenvalue_one_fin2 :
    minEigenvalue (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one = 1 := by
  apply le_antisymm
  · let e : Euc 2 := EuclideanSpace.single 0 1
    have hnorm : ‖e‖ ^ 2 = 1 := by simp [e]
    have hdot : dotProduct e.ofLp ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e.ofLp) = 1 := by
      rw [Matrix.one_mulVec, ← hnorm, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hle := minEigenvalue_mul_norm_sq_le_dotProduct
      (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one e
    rwa [hnorm, mul_one, hdot] at hle
  · rw [minEigenvalue_def, Finset.le_inf'_iff]; intro k _
    let h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
    let v : Euc 2 := h1.eigenvectorBasis k
    have hv1 : ‖v‖ = 1 := h1.eigenvectorBasis.orthonormal.norm_eq_one k
    have hmul : v.ofLp = (h1.eigenvalues k) • v.ofLp := by
      simpa [Matrix.one_mulVec] using h1.mulVec_eigenvectorBasis k
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h0 ↦ by
      have : v = 0 := WithLp.ofLp_injective 2 h0; rw [this, norm_zero] at hv1; norm_num at hv1)
    exact (mul_right_cancel₀ hj (by
      simpa [one_mul, Pi.smul_apply, smul_eq_mul] using congrFun hmul j)).le

/-- Nontrivial (`m = 2, p = 2, q = 2`) non-vacuity witness with `R w = (‖w‖ : EReal)`,
exhibiting level compactness, finite global minimizer existence for both `μ > 0` and `μ = 0`,
and unique inner KKT attainment. -/
theorem exists_relaxedJointObj_witness :
    ∃ (n : Fin 2 → ℕ)
      (X : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ)
      (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (hΛ : ∀ i, (Λ i).PosDef) (R : Euc 2 × Euc 2 → EReal) (η μ : ℝ),
      R = (fun w ↦ (‖w‖ : EReal)) ∧
      weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧
      0 < μ ∧
      IsLevelCompact (relaxedJointObj n X Z Y Λ R η μ) ∧
      (∃ zStar, zStar.2 ∈ nonnegCone 2 2 ∧ zStar.1 ∈ nonnegCone 2 2 ∧
        (∀ j, 0 < zStar.1.2 j) ∧ relaxedJointObj n X Z Y Λ R η μ zStar ≠ ⊤ ∧
        IsMinOn (relaxedJointObj n X Z Y Λ R η μ) Set.univ zStar) ∧
      (∀ w : Euc 2 × Euc 2,
        (∃! x, IsMinOn (fun u ↦ relaxedInnerObj n X Z Y Λ η μ u w) Set.univ x) ∧
        (∃! v : Euc 2, (∀ i, 0 ≤ v i) ∧
          kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
            (gradGammaLmeNegLogLik n X Z Y Λ) η μ
            ((relaxedSolMap n X Z Y Λ η μ w).1, (relaxedSolMap n X Z Y Λ η μ w).2, v) w = 0)) := by
  let n : Fin 2 → ℕ := fun _ ↦ 2
  let X : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Y : ∀ i, EuclideanSpace ℝ (Fin (n i)) := fun _ ↦ 0
  let Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun _ ↦ 1
  have hΛ : ∀ i, (Λ i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hΛ_herm : ∀ i, (Λ i).IsHermitian := fun i ↦ (hΛ i).isHermitian
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    refine le_antisymm Matrix.l2_opNorm_one_le ?_
    have h0 := Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    rwa [Matrix.one_apply_eq, norm_one] at h0
  have hnuGroup_eq : ∀ i : Fin 2, nuGroup n Z Λ hΛ_herm i = (1 / 2 : ℝ) := fun i ↦ by
    rw [nuGroup_of_pos n Z Λ hΛ_herm (i := i) Nat.zero_lt_two]
    dsimp [Z, Λ, n]; rw [minEigenvalue_one_fin2, hnorm_one]; norm_num
  have hnu_eq : weakConvexityNu n Z Λ hΛ_herm = (1 / 2 : ℝ) := by
    rw [weakConvexityNu_def]
    split_ifs with hm
    · exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hnuGroup_eq i).le)
        ((hnuGroup_eq 0) ▸ Finset.le_sup' (nuGroup n Z Λ hΛ_herm) (Finset.mem_univ 0))
    · exact absurd Nat.zero_lt_two hm
  have hbarEta_eq : weakConvexityBarEta n Z Λ hΛ_herm = 1 := by
    rw [weakConvexityBarEta_def, hnu_eq]; norm_num
  have hη : weakConvexityBarEta n Z Λ hΛ_herm < (2 : ℝ) := by rw [hbarEta_eq]; exact one_lt_two
  let R : Euc 2 × Euc 2 → EReal := fun w ↦ (‖w‖ : EReal)
  have hR_bot : ∀ w, R w ≠ ⊥ := fun w ↦ EReal.coe_ne_bot ‖w‖
  have hR_lsc : LowerSemicontinuous R :=
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous
  have hR_coer : IsOneCoercive R := ⟨1, zero_lt_one, 1, zero_lt_one, fun w _ ↦ by simp [R]⟩
  have hR_cond : ((1 : ℝ) = 0 → IsLevelCompact R) ∧ ((0 : ℝ) < 1 → IsOneCoercive R) :=
    ⟨fun h ↦ absurd h one_ne_zero, fun _ ↦ hR_coer⟩
  have hR_proper : ∃ w ∈ nonnegCone 2 2, R w ≠ ⊤ :=
    ⟨(0, 0), fun _ ↦ le_rfl, EReal.coe_ne_top _⟩
  obtain ⟨zStar, hz2, hz1, hzpos, hztop, hzmin⟩ :=
    exists_finite_minOn_relaxedJointObj n X Z Y Λ hΛ hη zero_le_one hR_bot hR_lsc hR_cond hR_proper
  exact ⟨n, X, Z, Y, Λ, hΛ, R, 2, 1, rfl, hη, one_pos,
    isLevelCompact_relaxedJointObj n X Z Y Λ hΛ hη zero_le_one hR_bot hR_lsc hR_cond,
    ⟨zStar, hz2, hz1, hzpos zero_lt_one, hztop, hzmin⟩,
    fun w ↦ ⟨existsUnique_isMinOn_relaxedInnerObj n X Z Y Λ hΛ hη zero_le_one w,
      existsUnique_kktMultiplier_relaxedSolMap n X Z Y Λ hΛ hη zero_le_one w⟩⟩

end KktAndWitness

end Papers.arxiv_2209_10575
