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

public import Papers.arxiv_2209_10575.LogBarrier
public import Papers.arxiv_2209_10575.Model
public import Papers.arxiv_2209_10575.RelaxationExistence
public import Papers.arxiv_2209_10575.WeakConvexity

import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import Papers.arxiv_2209_10575.BasicExistence

/-!
# Log-Barrier LME Objective and Global Minimizer Existence

Formalization under standard Lean axioms of the extended-real log-barrier LME objective
$\mathcal{L}(\beta, \gamma) + \phi_\mu(\gamma) + R(\beta, \gamma) + \delta_{\mathcal{C}}(\beta,
\gamma)$ (`\eqref{eq:log-barrier problem}`), its lower semicontinuity, level compactness,
diagonal equivalence with `relaxedJointObj`, and global minimizer attainment in Aravkin, Burke,
Sholokhov, and Zheng (`arXiv:2209.10575v1`).

## Main declarations

- `logBarrierLmeObj`, `logBarrierLmeObj_def`, `logBarrierLmeObj_ne_bot`,
  `logBarrierLmeObj_eq_top_of_notMem`, `logBarrierLmeObj_zero`, `logBarrierLmeObj_eq_coe_of_zero`,
  `logBarrierLmeObj_eq_coe_of_pos`, `logBarrierLmeObj_eq_top_of_pos_not_pos`,
  `relaxedJointObj_diag_eq_logBarrierLmeObj`, `lowerSemicontinuous_logBarrierLmeObj`,
  `isLevelCompact_logBarrierLmeObj`, `exists_finite_minOn_logBarrierLme`,
  `exists_minOn_logBarrierLme`.

## Source correspondence

Read against `FS-Theory.tex` (`arXiv:2209.10575v1`), Section 5.2
(`\label{ssec:existence and consistency}`): `\eqref{eq:log-barrier problem}` (`logBarrierLmeObj`,
`exists_finite_minOn_logBarrierLme`, `exists_minOn_logBarrierLme`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_10575

open Matrix Set
open scoped ComplexOrder

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### Log-Barrier LME Objective and Minimizer Existence -/

section LogBarrierLme

/-- Log-barrier LME objective `\LL(x) + \phi_\mu(\gamma) + R(x) + \delta_{\mathcal{C}}(x)`
for `\eqref{eq:log-barrier problem}` in Section 5.2 of `arXiv:2209.10575v1`. -/
noncomputable def logBarrierLmeObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (R : Euc p × Euc q → EReal) (μ : ℝ) (x : Euc p × Euc q) : EReal :=
  regularizedLmeObj n X Z Y Λ R x + logBarrier q μ x.2

/-- Definitional unfolding of `logBarrierLmeObj`. -/
theorem logBarrierLmeObj_def {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (R : Euc p × Euc q → EReal) (μ : ℝ) (x : Euc p × Euc q) :
    logBarrierLmeObj n X Z Y Λ R μ x =
      regularizedLmeObj n X Z Y Λ R x + logBarrier q μ x.2 := by
  rfl

/-- `logBarrierLmeObj` never takes the value `⊥` when `R` never takes `⊥`. -/
@[simp, grind .]
theorem logBarrierLmeObj_ne_bot {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {R : Euc p × Euc q → EReal} (hR_bot : ∀ w, R w ≠ ⊥) (μ : ℝ) (x : Euc p × Euc q) :
    logBarrierLmeObj n X Z Y Λ R μ x ≠ ⊥ := by
  rw [logBarrierLmeObj_def]
  exact EReal.add_ne_bot_iff.mpr
    ⟨regularizedLmeObj_ne_bot n X Z Y Λ hR_bot x, logBarrier_ne_bot q μ x.2⟩

/-- Outside `nonnegCone p q`, `logBarrierLmeObj` equals `⊤`. -/
@[simp, grind =]
theorem logBarrierLmeObj_eq_top_of_notMem {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {R : Euc p × Euc q → EReal} (hR_bot : ∀ w, R w ≠ ⊥) (μ : ℝ) {x : Euc p × Euc q}
    (hx : x ∉ nonnegCone p q) :
    logBarrierLmeObj n X Z Y Λ R μ x = ⊤ := by
  rw [logBarrierLmeObj_def, regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_notMem hx,
    EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hR_bot x⟩),
    EReal.top_add_of_ne_bot (logBarrier_ne_bot q μ x.2)]

/-- At `μ = 0`, `logBarrierLmeObj` agrees with `regularizedLmeObj`. -/
@[simp, grind =]
theorem logBarrierLmeObj_zero {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {R : Euc p × Euc q → EReal} (hR_bot : ∀ w, R w ≠ ⊥) (x : Euc p × Euc q) :
    logBarrierLmeObj n X Z Y Λ R 0 x = regularizedLmeObj n X Z Y Λ R x := by
  by_cases hx : x ∈ nonnegCone p q
  · rw [logBarrierLmeObj_def, logBarrier_zero,
      VariationalAnalysis.charIndicator_of_mem (show x.2 ∈ {γ : Euc q | ∀ j, 0 ≤ γ j} from hx),
      add_zero]
  · rw [logBarrierLmeObj_eq_top_of_notMem n X Z Y Λ hR_bot 0 hx, regularizedLmeObj_def,
      VariationalAnalysis.charIndicator_of_notMem hx,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hR_bot x⟩)]

/-- Finite evaluation of `logBarrierLmeObj` at `μ = 0` on `nonnegCone p q`. -/
@[simp, grind =]
theorem logBarrierLmeObj_eq_coe_of_zero {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {R : Euc p × Euc q → EReal} {x : Euc p × Euc q} (hx : x ∈ nonnegCone p q)
    (hR_bot : R x ≠ ⊥) (hR_top : R x ≠ ⊤) :
    logBarrierLmeObj n X Z Y Λ R 0 x =
      ((lmeDiagNegLogLik n X Z Y Λ x.1 x.2 + (R x).toReal : ℝ) : EReal) := by
  have hRx : R x = ((R x).toReal : EReal) := (EReal.coe_toReal hR_top hR_bot).symm
  rw [logBarrierLmeObj_def, regularizedLmeObj_def, VariationalAnalysis.charIndicator_of_mem hx,
    add_zero, logBarrier_zero,
    VariationalAnalysis.charIndicator_of_mem (show x.2 ∈ {γ : Euc q | ∀ j, 0 ≤ γ j} from hx),
    add_zero]
  conv_lhs => rw [hRx, ← EReal.coe_add]

/-- Finite evaluation of `logBarrierLmeObj` at `0 < μ` when `∀ j, 0 < x.2 j`. -/
@[simp, grind =]
theorem logBarrierLmeObj_eq_coe_of_pos {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {R : Euc p × Euc q → EReal} {μ : ℝ} (hμ : 0 < μ) {x : Euc p × Euc q}
    (hx : ∀ j, 0 < x.2 j) (hR_bot : R x ≠ ⊥) (hR_top : R x ≠ ⊤) :
    logBarrierLmeObj n X Z Y Λ R μ x =
      ((lmeDiagNegLogLik n X Z Y Λ x.1 x.2 + (-μ * ∑ j : Fin q, Real.log (x.2 j / μ)) +
        (R x).toReal : ℝ) : EReal) := by
  have hx_cone : x ∈ nonnegCone p q := fun j ↦ (hx j).le
  have hRx : R x = ((R x).toReal : EReal) := (EReal.coe_toReal hR_top hR_bot).symm
  rw [logBarrierLmeObj_def, regularizedLmeObj_def,
    VariationalAnalysis.charIndicator_of_mem hx_cone, add_zero, logBarrier_of_pos hμ hx]
  conv_lhs => rw [hRx, ← EReal.coe_add, ← EReal.coe_add]
  congr 1; ring

/-- When `0 < μ` and some `γ`-coordinate is nonpositive, `logBarrierLmeObj` equals `⊤`. -/
@[simp, grind =]
theorem logBarrierLmeObj_eq_top_of_pos_not_pos {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {R : Euc p × Euc q → EReal} (hR_bot : ∀ w, R w ≠ ⊥) {μ : ℝ} (hμ : 0 < μ)
    {x : Euc p × Euc q} (hx : ¬ ∀ j, 0 < x.2 j) :
    logBarrierLmeObj n X Z Y Λ R μ x = ⊤ := by
  rw [logBarrierLmeObj_def, logBarrier_of_pos_not_pos hμ hx,
    EReal.add_top_of_ne_bot (regularizedLmeObj_ne_bot n X Z Y Λ hR_bot x)]

/-- Diagonal evaluation identity: `relaxedJointObj n X Z Y Λ R η μ (x, x)` equals
`logBarrierLmeObj n X Z Y Λ R μ x`. -/
theorem relaxedJointObj_diag_eq_logBarrierLmeObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (R : Euc p × Euc q → EReal) (η μ : ℝ) (x : Euc p × Euc q) :
    relaxedJointObj n X Z Y Λ R η μ (x, x) = logBarrierLmeObj n X Z Y Λ R μ x := by
  rw [relaxedJointObj_def, relaxedInnerObj_def, logBarrierLmeObj_def, regularizedLmeObj_def]
  simp only [sub_self, couplingQuad_zero, EReal.coe_zero, add_zero]
  abel

private lemma regularizedLmeObj_barrier_eq {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (R : Euc p × Euc q → EReal) (μ : ℝ) :
    regularizedLmeObj n X Z Y Λ (fun w ↦ logBarrier q μ w.2 + R w) =
      logBarrierLmeObj n X Z Y Λ R μ := by
  ext x; rw [regularizedLmeObj_def, logBarrierLmeObj_def, regularizedLmeObj_def]; abel

private lemma logBarrier_add_regularized_props {p q : ℕ}
    {R : Euc p × Euc q → EReal} {μ : ℝ} (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥)
    (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R)) :
    (∀ w, logBarrier q μ w.2 + R w ≠ ⊥) ∧
      LowerSemicontinuous (fun w ↦ logBarrier q μ w.2 + R w) ∧
      IsLevelCompact (fun w ↦ logBarrier q μ w.2 + R w) := by
  have hbot : ∀ w : Euc p × Euc q, logBarrier q μ w.2 + R w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.mpr ⟨logBarrier_ne_bot q μ w.2, hR_bot w⟩
  have hlsc : LowerSemicontinuous (fun w : Euc p × Euc q ↦ logBarrier q μ w.2 + R w) :=
    ((lowerSemicontinuous_logBarrier hμ).comp continuous_snd).add' hR_lsc fun w ↦
      EReal.continuousAt_add (.inr (hR_bot w)) (.inl (logBarrier_ne_bot q μ w.2))
  refine ⟨hbot, hlsc, ?_⟩
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · refine ⟨fun c ↦ hlsc.isClosed_preimage (c : EReal), fun c ↦ ?_⟩
    exact ((hR_cond.1 rfl).2 c).subset fun w hw ↦ by
      have hnn : (0 : EReal) ≤ logBarrier q 0 w.2 := by
        rw [logBarrier_zero]; exact VariationalAnalysis.charIndicator_nonneg _ w.2
      calc R w = 0 + R w := (zero_add _).symm
        _ ≤ logBarrier q 0 w.2 + R w := add_le_add_left hnn (R w)
        _ ≤ (c : EReal) := hw
  · exact isLevelCompact_logBarrier_add hμ_pos hR_bot hR_lsc (hR_cond.2 hμ_pos)

/-- Lower semicontinuity of `logBarrierLmeObj` for `0 ≤ μ`. -/
theorem lowerSemicontinuous_logBarrierLmeObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {μ : ℝ} (hμ : 0 ≤ μ)
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R) :
    LowerSemicontinuous (logBarrierLmeObj n X Z Y Λ R μ) := by
  have hbot : ∀ w : Euc p × Euc q, logBarrier q μ w.2 + R w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.mpr ⟨logBarrier_ne_bot q μ w.2, hR_bot w⟩
  have hlsc : LowerSemicontinuous (fun w : Euc p × Euc q ↦ logBarrier q μ w.2 + R w) :=
    ((lowerSemicontinuous_logBarrier hμ).comp continuous_snd).add' hR_lsc fun w ↦
      EReal.continuousAt_add (.inr (hR_bot w)) (.inl (logBarrier_ne_bot q μ w.2))
  rw [← regularizedLmeObj_barrier_eq n X Z Y Λ R μ]
  exact lowerSemicontinuous_regularizedLmeObj n X Z Y Λ hΛ hbot hlsc

/-- Level compactness of `logBarrierLmeObj` under the Theorem 3 / Theorem 4 hypotheses on `R`. -/
theorem isLevelCompact_logBarrierLmeObj {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {μ : ℝ} (hμ : 0 ≤ μ)
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R)) :
    IsLevelCompact (logBarrierLmeObj n X Z Y Λ R μ) := by
  obtain ⟨hbot, hlsc, hlc⟩ := logBarrier_add_regularized_props hμ hR_bot hR_lsc hR_cond
  rw [← regularizedLmeObj_barrier_eq n X Z Y Λ R μ]
  exact isLevelCompact_lmeDiagNegLogLik_add n X Z Y Λ hΛ hbot hlsc hlc

/-- Finite-valued global minimizer attainment for `\eqref{eq:log-barrier problem}` under interior
properness `∃ w₀ ∈ nonnegCone p q, (0 < μ → ∀ j, 0 < w₀.2 j) ∧ R w₀ ≠ ⊤`. -/
theorem exists_finite_minOn_logBarrierLme {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {μ : ℝ} (hμ : 0 ≤ μ)
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (hR_int : ∃ w₀ ∈ nonnegCone p q, (0 < μ → ∀ j, 0 < w₀.2 j) ∧ R w₀ ≠ ⊤) :
    ∃ xStar ∈ nonnegCone p q, (0 < μ → ∀ j, 0 < xStar.2 j) ∧
      logBarrierLmeObj n X Z Y Λ R μ xStar ≠ ⊤ ∧
      IsMinOn (logBarrierLmeObj n X Z Y Λ R μ) Set.univ xStar ∧
      IsMinOn (logBarrierLmeObj n X Z Y Λ R μ) (nonnegCone p q) xStar := by
  obtain ⟨hbot, hlsc, hlc⟩ := logBarrier_add_regularized_props hμ hR_bot hR_lsc hR_cond
  obtain ⟨w₀, hw₀_cone, hw₀_pos, hw₀_top⟩ := hR_int
  have hproper : ∃ w ∈ nonnegCone p q, logBarrier q μ w.2 + R w ≠ ⊤ := by
    refine ⟨w₀, hw₀_cone, EReal.add_ne_top ?_ hw₀_top⟩
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · rw [logBarrier_zero,
        VariationalAnalysis.charIndicator_of_mem (show w₀.2 ∈ {γ : Euc q | ∀ j, 0 ≤ γ j} from
          hw₀_cone)]
      exact EReal.coe_ne_top 0
    · rw [logBarrier_of_pos hμ_pos (hw₀_pos hμ_pos)]; exact EReal.coe_ne_top _
  obtain ⟨xStar, hxStar_cone, hxStar_top, hxStar_univ, hxStar_min⟩ :=
    exists_finite_minOn_lmeDiagNegLogLik_add n X Z Y Λ hΛ hbot hlsc hlc hproper
  rw [regularizedLmeObj_barrier_eq] at hxStar_top hxStar_univ hxStar_min
  have hxStar_pos : 0 < μ → ∀ j, 0 < xStar.2 j := fun hμ_pos ↦ by
    by_contra hnot
    exact hxStar_top (logBarrierLmeObj_eq_top_of_pos_not_pos n X Z Y Λ hR_bot hμ_pos hnot)
  exact ⟨xStar, hxStar_cone, hxStar_pos, hxStar_top, hxStar_univ, hxStar_min⟩

/-- Unconditional global minimizer existence for `\eqref{eq:log-barrier problem}`. -/
theorem exists_minOn_logBarrierLme {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {μ : ℝ} (hμ : 0 ≤ μ)
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R)) :
    ∃ xStar ∈ nonnegCone p q,
      IsMinOn (logBarrierLmeObj n X Z Y Λ R μ) Set.univ xStar ∧
      IsMinOn (logBarrierLmeObj n X Z Y Λ R μ) (nonnegCone p q) xStar := by
  obtain ⟨hbot, hlsc, hlc⟩ := logBarrier_add_regularized_props hμ hR_bot hR_lsc hR_cond
  obtain ⟨xStar, hxStar_cone, hxStar_univ, hxStar_min⟩ :=
    exists_minOn_lmeDiagNegLogLik_add n X Z Y Λ hΛ hbot hlsc hlc
  rw [regularizedLmeObj_barrier_eq] at hxStar_univ hxStar_min
  exact ⟨xStar, hxStar_cone, hxStar_univ, hxStar_min⟩

end LogBarrierLme

end Papers.arxiv_2209_10575
