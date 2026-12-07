module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v2), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.PerspectiveRecession
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quadratic Coupling, Log-Barrier Perspective, and Level Compactness

Formalization in Lean with standard axioms of the relaxation coupling quadratic, the perspective
of the negative logarithm, the log-barrier penalty, and level-compactness / 1-coercivity
properties from Sections 3 and 5.2 of Aravkin, Burke, Sholokhov, and Zheng, *Analysis of
Relaxation Methods for Feature Selection in Mixed Effects Models* (`arXiv:2209.10575v2`).

## Main declarations

- **Coupling quadratic**: `couplingQuad`, `couplingQuad_def`, `couplingQuad_zero`,
  `couplingQuad_nonneg`, `convexOn_couplingQuad`.
- **Negative-log perspective and log-barrier**: `negLogPerspective`, `negLogPerspective_def`,
  `negLogPerspective_of_pos`, `negLogPerspective_of_pos_not_pos`, `negLogPerspective_zero`,
  `negLogPerspective_of_neg`, `negLogPerspective_ne_bot`, `logBarrier`, `logBarrier_def`,
  `logBarrier_of_pos`, `logBarrier_of_pos_not_pos`, `logBarrier_zero`, `logBarrier_of_neg`,
  `logBarrier_ne_bot`.
- **Joint convexity and lower semicontinuity**: `convex_epigraph_negLogPerspective`,
  `lowerSemicontinuous_negLogPerspective`, `convex_epigraph_logBarrier`,
  `lowerSemicontinuous_logBarrier`.
- **Level compactness and 1-coercivity**: `IsLevelCompact`, `isLevelCompact_def`,
  `isLevelCompact_iff`, `IsLevelCompact.isCompact_sublevel`, `IsOneCoercive`, `isOneCoercive_def`,
  `isOneCoercive_iff`, `isOneCoercive_iff_liminf`, `IsOneCoercive.linear_lower_bound`,
  `IsOneCoercive.isLevelCompact`, `isLevelCompact_logBarrier_add`, and
  `exists_logBarrier_add_levelCompact_witness`.

## Source correspondence

Read against `FS-Theory.tex` (`arXiv:2209.10575v2`):

- Section 3 (`\label{sec:relax}`, `\eqref{eq:kappa}`): `couplingQuad`, `negLogPerspective`,
  `logBarrier`, `convex_epigraph_negLogPerspective`, `lowerSemicontinuous_negLogPerspective`,
  `convex_epigraph_logBarrier`, `lowerSemicontinuous_logBarrier`.
- Section 5.2 (`\label{ssec:existence and consistency}`, `\label{lem:lb plus 1c}`):
  `IsLevelCompact`, `IsOneCoercive`, `IsOneCoercive.linear_lower_bound`,
  `IsOneCoercive.isLevelCompact`, and `isLevelCompact_logBarrier_add`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2209_10575

/-! ### Private Helpers -/

private lemma neg_mul_log_div_combo_le {t₁ t₂ μ₁ μ₂ a b : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    -(a * μ₁ + b * μ₂) * Real.log ((a * t₁ + b * t₂) / (a * μ₁ + b * μ₂)) ≤
      a * (-μ₁ * Real.log (t₁ / μ₁)) + b * (-μ₂ * Real.log (t₂ / μ₂)) := by
  let f : ℝ → ℝ := fun t ↦ -Real.log t
  have hf : ConvexOn ℝ (Set.Ioi 0) f := strictConcaveOn_log_Ioi.concaveOn.neg
  have hpersp := TauCeti.convexOn_realPerspective hf
  let p₁ : ℝ × ℝ := (t₁, μ₁)
  let p₂ : ℝ × ℝ := (t₂, μ₂)
  have hp₁ : p₁ ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.Ioi 0} :=
    ⟨hμ₁, mul_pos (inv_pos.2 hμ₁) ht₁⟩
  have hp₂ : p₂ ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.Ioi 0} :=
    ⟨hμ₂, mul_pos (inv_pos.2 hμ₂) ht₂⟩
  have hmem := hpersp.1 hp₁ hp₂ ha hb hab
  have hcomb := hpersp.2 hp₁ hp₂ ha hb hab
  rw [TauCeti.realPerspective_of_pos f hmem.1, TauCeti.realPerspective_of_pos f hp₁.1,
    TauCeti.realPerspective_of_pos f hp₂.1] at hcomb
  simp only [p₁, p₂, f, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, inv_mul_eq_div] at hcomb
  linarith

private lemma mul_log_ge_neg_two_sqrt {μ : ℝ} (hμ : 0 < μ) :
    -2 * Real.sqrt μ ≤ μ * Real.log μ := by
  have hs_pos : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.2 hs_pos)
  have hinv_sq : (1 : ℝ) / μ = (1 / Real.sqrt μ) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hμ.le]
  have hneg_log : -Real.log μ ≤ 2 / Real.sqrt μ := by
    calc
      -Real.log μ = Real.log (1 / μ) := by rw [one_div, Real.log_inv]
      _ = Real.log ((1 / Real.sqrt μ) ^ 2) := by rw [hinv_sq]
      _ = 2 * Real.log (1 / Real.sqrt μ) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (1 / Real.sqrt μ - 1) := by linarith
      _ = 2 / Real.sqrt μ - 2 := by ring
      _ ≤ 2 / Real.sqrt μ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hneg_log hμ.le
  have hsimp : μ * (2 / Real.sqrt μ) = 2 * Real.sqrt μ := by
    calc
      μ * (2 / Real.sqrt μ) = 2 * (μ / Real.sqrt μ) := by ring
      _ = 2 * Real.sqrt μ := by rw [Real.div_sqrt]
  linarith

private lemma lowerSemicontinuous_ereal_add {X : Type*} [TopologicalSpace X]
    {f g : X → EReal} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) :=
  hf.add' hg fun x ↦ EReal.continuousAt_add (.inr (hg_bot x)) (.inl (hf_bot x))

private lemma continuousAt_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousAt_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_le_card_mul_norm_of_nonneg {q : ℕ} {γ : EuclideanSpace ℝ (Fin q)}
    (hγ : ∀ i, 0 ≤ γ i) : ∑ i, γ i ≤ (q : ℝ) * ‖γ‖ := by
  calc
    ∑ i : Fin q, γ i ≤ ∑ _i : Fin q, ‖γ‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [Real.norm_of_nonneg (hγ i)] using PiLp.norm_apply_le γ i
    _ = (q : ℝ) * ‖γ‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Coupling Quadratic Function -/

section CouplingQuad

/-- Coupling quadratic function $\kappa_\eta(y, z) = \frac{\eta}{2}(\|y\|^2 + \|z\|^2)$ used to
tether the primal variables $(\beta, \gamma)$ to the auxiliary variables
$(\tilde\beta, \tilde\gamma)$. -/
noncomputable def couplingQuad {p q : ℕ} (η : ℝ) (y : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (η / 2) * (‖y‖ ^ 2 + ‖z‖ ^ 2)

/-- Definitional unfolding of `couplingQuad`. -/
theorem couplingQuad_def {p q : ℕ} (η : ℝ) (y : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) :
    couplingQuad η y z = (η / 2) * (‖y‖ ^ 2 + ‖z‖ ^ 2) :=
  rfl

/-- Evaluation of `couplingQuad` at the origin. -/
@[simp, grind =]
theorem couplingQuad_zero {p q : ℕ} (η : ℝ) :
    couplingQuad η (0 : EuclideanSpace ℝ (Fin p)) (0 : EuclideanSpace ℝ (Fin q)) = 0 := by
  simp [couplingQuad_def]

/-- Nonnegativity of `couplingQuad` whenever `0 ≤ η`. -/
theorem couplingQuad_nonneg {p q : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (y : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) :
    0 ≤ couplingQuad η y z := by
  rw [couplingQuad_def]
  positivity

/-- Joint convexity of `(y, z) ↦ couplingQuad η y z` on `EuclideanSpace ℝ (Fin p) ×
EuclideanSpace ℝ (Fin q)` whenever `0 ≤ η`. -/
theorem convexOn_couplingQuad {p q : ℕ} {η : ℝ} (hη : 0 ≤ η) :
    ConvexOn ℝ Set.univ
      (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        couplingQuad η w.1 w.2) := by
  have h1 : ConvexOn ℝ Set.univ
      (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖w.1‖ ^ 2) :=
    (convexOn_univ_norm.comp_linearMap
      (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))).pow
      (fun _ _ ↦ norm_nonneg _) 2
  have h2 : ConvexOn ℝ Set.univ
      (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖w.2‖ ^ 2) :=
    (convexOn_univ_norm.comp_linearMap
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))).pow
      (fun _ _ ↦ norm_nonneg _) 2
  simpa [couplingQuad_def, smul_eq_mul] using (h1.add h2).smul (div_nonneg hη zero_le_two)

end CouplingQuad

/-! ### Perspective of the Negative Logarithm and Log-Barrier Function -/

section LogBarrierDef

/-- Perspective of the negative logarithm $\varphi(\gamma, \mu)$ on
`EuclideanSpace ℝ (Fin q) × ℝ`, equal to $-\mu \sum_{i=1}^q \ln(\gamma_i / \mu)$ for $\mu > 0$
and $\gamma > 0$ componentwise, $\delta_{\mathbb{R}^q_+}(\gamma)$ at $\mu = 0$, and $+\infty$
otherwise. -/
noncomputable def negLogPerspective (q : ℕ) (γ : EuclideanSpace ℝ (Fin q)) (μ : ℝ) : EReal := by
  classical exact
    if 0 < μ then
      if ∀ i, 0 < γ i then ((-μ * ∑ i, Real.log (γ i / μ) : ℝ) : EReal) else ⊤
    else if μ = 0 then
      VariationalAnalysis.charIndicator {γ | ∀ i, 0 ≤ γ i} γ
    else ⊤

/-- Definitional unfolding of `negLogPerspective`. -/
theorem negLogPerspective_def (q : ℕ) (γ : EuclideanSpace ℝ (Fin q)) (μ : ℝ) :
    negLogPerspective q γ μ =
      (by classical exact
        if 0 < μ then
          if ∀ i, 0 < γ i then ((-μ * ∑ i, Real.log (γ i / μ) : ℝ) : EReal) else ⊤
        else if μ = 0 then
          VariationalAnalysis.charIndicator {γ | ∀ i, 0 ≤ γ i} γ
        else ⊤) :=
  rfl

/-- On the open orthant `0 < μ` and `∀ i, 0 < γ i`, `negLogPerspective q γ μ` equals
`((-μ * ∑ i, Real.log (γ i / μ) : ℝ) : EReal)`. -/
@[simp, grind =]
theorem negLogPerspective_of_pos {q : ℕ} {γ : EuclideanSpace ℝ (Fin q)} {μ : ℝ}
    (hμ : 0 < μ) (hγ : ∀ i, 0 < γ i) :
    negLogPerspective q γ μ = ((-μ * ∑ i, Real.log (γ i / μ) : ℝ) : EReal) := by
  classical simp [negLogPerspective, hμ, hγ]

/-- When `0 < μ` and some coordinate of `γ` is nonpositive, `negLogPerspective q γ μ = ⊤`. -/
@[simp, grind =]
theorem negLogPerspective_of_pos_not_pos {q : ℕ} {γ : EuclideanSpace ℝ (Fin q)} {μ : ℝ}
    (hμ : 0 < μ) (hγ : ¬ ∀ i, 0 < γ i) :
    negLogPerspective q γ μ = ⊤ := by
  classical simp [negLogPerspective, hμ, hγ]

/-- At `μ = 0`, `negLogPerspective q γ 0` reduces to the characteristic indicator of the
nonnegative orthant `{γ | ∀ i, 0 ≤ γ i}`. -/
@[simp, grind =]
theorem negLogPerspective_zero (q : ℕ) (γ : EuclideanSpace ℝ (Fin q)) :
    negLogPerspective q γ 0 = VariationalAnalysis.charIndicator {γ | ∀ i, 0 ≤ γ i} γ := by
  classical simp [negLogPerspective]

/-- For `μ < 0`, `negLogPerspective q γ μ = ⊤`. -/
@[simp, grind =]
theorem negLogPerspective_of_neg {q : ℕ} (γ : EuclideanSpace ℝ (Fin q)) {μ : ℝ}
    (hμ : μ < 0) :
    negLogPerspective q γ μ = ⊤ := by
  classical simp [negLogPerspective, not_lt.2 hμ.le, hμ.ne]

/-- `negLogPerspective` never takes the value `⊥`. -/
@[simp, grind .]
theorem negLogPerspective_ne_bot (q : ℕ) (γ : EuclideanSpace ℝ (Fin q)) (μ : ℝ) :
    negLogPerspective q γ μ ≠ ⊥ := by
  classical
  rw [negLogPerspective_def]
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot
  · exact VariationalAnalysis.charIndicator_ne_bot _ _
  · exact top_ne_bot

/-- Log-barrier function $\phi_\mu(\gamma) := \varphi(\gamma, \mu)$ for barrier parameter
$\mu \ge 0$. -/
noncomputable def logBarrier (q : ℕ) (μ : ℝ) (γ : EuclideanSpace ℝ (Fin q)) : EReal :=
  negLogPerspective q γ μ

/-- Definitional unfolding of `logBarrier`. -/
theorem logBarrier_def (q : ℕ) (μ : ℝ) (γ : EuclideanSpace ℝ (Fin q)) :
    logBarrier q μ γ = negLogPerspective q γ μ :=
  rfl

/-- Evaluation of `logBarrier q μ γ` for `0 < μ` and `∀ i, 0 < γ i`. -/
@[simp, grind =]
theorem logBarrier_of_pos {q : ℕ} {μ : ℝ} {γ : EuclideanSpace ℝ (Fin q)}
    (hμ : 0 < μ) (hγ : ∀ i, 0 < γ i) :
    logBarrier q μ γ = ((-μ * ∑ i, Real.log (γ i / μ) : ℝ) : EReal) :=
  negLogPerspective_of_pos hμ hγ

/-- Evaluation of `logBarrier q μ γ` when `0 < μ` and some coordinate of `γ` is nonpositive. -/
@[simp, grind =]
theorem logBarrier_of_pos_not_pos {q : ℕ} {μ : ℝ} {γ : EuclideanSpace ℝ (Fin q)}
    (hμ : 0 < μ) (hγ : ¬ ∀ i, 0 < γ i) :
    logBarrier q μ γ = ⊤ :=
  negLogPerspective_of_pos_not_pos hμ hγ

/-- At `μ = 0`, `logBarrier q 0 γ` is the characteristic indicator of `{γ | ∀ i, 0 ≤ γ i}`. -/
@[simp, grind =]
theorem logBarrier_zero (q : ℕ) (γ : EuclideanSpace ℝ (Fin q)) :
    logBarrier q 0 γ = VariationalAnalysis.charIndicator {γ | ∀ i, 0 ≤ γ i} γ :=
  negLogPerspective_zero q γ

/-- For `μ < 0`, `logBarrier q μ γ = ⊤`. -/
@[simp, grind =]
theorem logBarrier_of_neg {q : ℕ} {μ : ℝ} (hμ : μ < 0) (γ : EuclideanSpace ℝ (Fin q)) :
    logBarrier q μ γ = ⊤ :=
  negLogPerspective_of_neg γ hμ

/-- `logBarrier` never takes the value `⊥`. -/
@[simp, grind .]
theorem logBarrier_ne_bot (q : ℕ) (μ : ℝ) (γ : EuclideanSpace ℝ (Fin q)) :
    logBarrier q μ γ ≠ ⊥ :=
  negLogPerspective_ne_bot q γ μ

end LogBarrierDef

/-! ### Joint Convexity and Lower Semicontinuity -/

section ConvexityAndLSC

private lemma le_coe_negLogPerspective_of_zero {q : ℕ} {γ : EuclideanSpace ℝ (Fin q)} {r : ℝ}
    (h : negLogPerspective q γ 0 ≤ (r : EReal)) :
    (∀ i, 0 ≤ γ i) ∧ 0 ≤ r := by
  rw [negLogPerspective_zero] at h
  have hmem : γ ∈ {γ : EuclideanSpace ℝ (Fin q) | ∀ i, 0 ≤ γ i} := by
    by_contra hnot
    rw [VariationalAnalysis.charIndicator_of_notMem hnot, top_le_iff] at h
    exact EReal.coe_ne_top r h
  rw [VariationalAnalysis.charIndicator_of_mem hmem, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
  exact ⟨hmem, h⟩

private lemma le_coe_negLogPerspective_of_pos {q : ℕ} {γ : EuclideanSpace ℝ (Fin q)} {μ r : ℝ}
    (hμ : 0 < μ) (h : negLogPerspective q γ μ ≤ (r : EReal)) :
    (∀ i, 0 < γ i) ∧ -μ * ∑ i, Real.log (γ i / μ) ≤ r := by
  have hγ : ∀ i, 0 < γ i := by
    by_contra hnot
    rw [negLogPerspective_of_pos_not_pos hμ hnot, top_le_iff] at h
    exact EReal.coe_ne_top r h
  rw [negLogPerspective_of_pos hμ hγ, EReal.coe_le_coe_iff] at h
  exact ⟨hγ, h⟩

private lemma nonneg_of_le_coe_negLogPerspective {q : ℕ} {γ : EuclideanSpace ℝ (Fin q)} {μ r : ℝ}
    (h : negLogPerspective q γ μ ≤ (r : EReal)) : 0 ≤ μ := by
  by_contra! hneg
  rw [negLogPerspective_of_neg γ hneg, top_le_iff] at h
  exact EReal.coe_ne_top r h

/-- Joint convexity of the real epigraph of `negLogPerspective q` in
`(EuclideanSpace ℝ (Fin q) × ℝ) × ℝ`. -/
theorem convex_epigraph_negLogPerspective {q : ℕ} :
    Convex ℝ
      {p : (EuclideanSpace ℝ (Fin q) × ℝ) × ℝ |
        negLogPerspective q p.1.1 p.1.2 ≤ (p.2 : EReal)} := by
  rintro ⟨⟨γ₁, μ₁⟩, r₁⟩ hp₁ ⟨⟨γ₂, μ₂⟩, r₂⟩ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp₁ hp₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hp₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa using hp₁
  have hμ₁ : 0 ≤ μ₁ := nonneg_of_le_coe_negLogPerspective hp₁
  have hμ₂ : 0 ≤ μ₂ := nonneg_of_le_coe_negLogPerspective hp₂
  rcases eq_or_lt_of_le hμ₁ with rfl | hμ₁_pos <;> rcases eq_or_lt_of_le hμ₂ with rfl | hμ₂_pos
  · obtain ⟨hγ₁, hr₁⟩ := le_coe_negLogPerspective_of_zero hp₁
    obtain ⟨hγ₂, hr₂⟩ := le_coe_negLogPerspective_of_zero hp₂
    have hγ : ∀ i, 0 ≤ (a • γ₁ + b • γ₂) i := fun i ↦ by
      simpa using add_nonneg (mul_nonneg ha (hγ₁ i)) (mul_nonneg hb (hγ₂ i))
    have hzero : a * (0 : ℝ) + b * 0 = 0 := by ring
    rw [hzero, negLogPerspective_zero, VariationalAnalysis.charIndicator_of_mem hγ,
      ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂)
  · obtain ⟨hγ₁, hr₁⟩ := le_coe_negLogPerspective_of_zero hp₁
    obtain ⟨hγ₂, hr₂⟩ := le_coe_negLogPerspective_of_pos hμ₂_pos hp₂
    have hμ : 0 < a * 0 + b * μ₂ := by simpa using mul_pos hb_pos hμ₂_pos
    have hγ : ∀ i, 0 < (a • γ₁ + b • γ₂) i := fun i ↦ by
      have h1 : 0 ≤ a * γ₁ i := mul_nonneg ha (hγ₁ i)
      have h2 : 0 < b * γ₂ i := mul_pos hb_pos (hγ₂ i)
      simpa using add_pos_of_nonneg_of_pos h1 h2
    rw [negLogPerspective_of_pos hμ hγ, EReal.coe_le_coe_iff]
    have hsum :
        -(a * 0 + b * μ₂) * ∑ i, Real.log ((a • γ₁ + b • γ₂) i / (a * 0 + b * μ₂)) ≤
          b * (-μ₂ * ∑ i, Real.log (γ₂ i / μ₂)) := by
      have hterm : ∀ i : Fin q,
          -((a * 0 + b * μ₂) * Real.log ((a • γ₁ + b • γ₂) i / (a * 0 + b * μ₂))) ≤
            (b * -μ₂) * Real.log (γ₂ i / μ₂) := by
        intro i
        have h1 : 0 ≤ a * γ₁ i := mul_nonneg ha (hγ₁ i)
        have h2 : b * γ₂ i ≤ a * γ₁ i + b * γ₂ i := le_add_of_nonneg_left h1
        have hdiv : (b * γ₂ i) / (b * μ₂) ≤ (a • γ₁ + b • γ₂) i / (b * μ₂) := by
          simpa using div_le_div_of_nonneg_right h2 (mul_pos hb_pos hμ₂_pos).le
        have hcancel : (b * γ₂ i) / (b * μ₂) = γ₂ i / μ₂ := by field_simp [hb_pos.ne']
        have hratio : γ₂ i / μ₂ ≤ (a • γ₁ + b • γ₂) i / (b * μ₂) := hcancel ▸ hdiv
        have hlog := Real.log_le_log (div_pos (hγ₂ i) hμ₂_pos) hratio
        have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hb_pos hμ₂_pos).le
        have hμ_eq : a * (0 : ℝ) + b * μ₂ = b * μ₂ := by ring
        rw [hμ_eq]
        linarith
      have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
      linarith
    have hbr₂ : b * (-μ₂ * ∑ i, Real.log (γ₂ i / μ₂)) ≤ b * r₂ :=
      mul_le_mul_of_nonneg_left hr₂ hb
    linarith [mul_nonneg ha hr₁]
  · obtain ⟨hγ₁, hr₁⟩ := le_coe_negLogPerspective_of_pos hμ₁_pos hp₁
    obtain ⟨hγ₂, hr₂⟩ := le_coe_negLogPerspective_of_zero hp₂
    have hμ : 0 < a * μ₁ + b * 0 := by simpa using mul_pos ha_pos hμ₁_pos
    have hγ : ∀ i, 0 < (a • γ₁ + b • γ₂) i := fun i ↦ by
      have h1 : 0 < a * γ₁ i := mul_pos ha_pos (hγ₁ i)
      have h2 : 0 ≤ b * γ₂ i := mul_nonneg hb (hγ₂ i)
      simpa using add_pos_of_pos_of_nonneg h1 h2
    rw [negLogPerspective_of_pos hμ hγ, EReal.coe_le_coe_iff]
    have hsum :
        -(a * μ₁ + b * 0) * ∑ i, Real.log ((a • γ₁ + b • γ₂) i / (a * μ₁ + b * 0)) ≤
          a * (-μ₁ * ∑ i, Real.log (γ₁ i / μ₁)) := by
      have hterm : ∀ i : Fin q,
          -((a * μ₁ + b * 0) * Real.log ((a • γ₁ + b • γ₂) i / (a * μ₁ + b * 0))) ≤
            (a * -μ₁) * Real.log (γ₁ i / μ₁) := by
        intro i
        have h2 : 0 ≤ b * γ₂ i := mul_nonneg hb (hγ₂ i)
        have h1 : a * γ₁ i ≤ a * γ₁ i + b * γ₂ i := le_add_of_nonneg_right h2
        have hdiv : (a * γ₁ i) / (a * μ₁) ≤ (a • γ₁ + b • γ₂) i / (a * μ₁) := by
          simpa using div_le_div_of_nonneg_right h1 (mul_pos ha_pos hμ₁_pos).le
        have hcancel : (a * γ₁ i) / (a * μ₁) = γ₁ i / μ₁ := by field_simp [ha_pos.ne']
        have hratio : γ₁ i / μ₁ ≤ (a • γ₁ + b • γ₂) i / (a * μ₁) := hcancel ▸ hdiv
        have hlog := Real.log_le_log (div_pos (hγ₁ i) hμ₁_pos) hratio
        have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos ha_pos hμ₁_pos).le
        have hμ_eq : a * μ₁ + b * (0 : ℝ) = a * μ₁ := by ring
        rw [hμ_eq]
        linarith
      have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
      linarith
    have har₁ : a * (-μ₁ * ∑ i, Real.log (γ₁ i / μ₁)) ≤ a * r₁ :=
      mul_le_mul_of_nonneg_left hr₁ ha
    linarith [mul_nonneg hb hr₂]
  · obtain ⟨hγ₁, hr₁⟩ := le_coe_negLogPerspective_of_pos hμ₁_pos hp₁
    obtain ⟨hγ₂, hr₂⟩ := le_coe_negLogPerspective_of_pos hμ₂_pos hp₂
    have hμ : 0 < a * μ₁ + b * μ₂ := add_pos (mul_pos ha_pos hμ₁_pos) (mul_pos hb_pos hμ₂_pos)
    have hγ : ∀ i, 0 < (a • γ₁ + b • γ₂) i := fun i ↦ by
      simpa using add_pos (mul_pos ha_pos (hγ₁ i)) (mul_pos hb_pos (hγ₂ i))
    rw [negLogPerspective_of_pos hμ hγ, EReal.coe_le_coe_iff]
    have hsum :
        -(a * μ₁ + b * μ₂) * ∑ i, Real.log ((a • γ₁ + b • γ₂) i / (a * μ₁ + b * μ₂)) ≤
          a * (-μ₁ * ∑ i, Real.log (γ₁ i / μ₁)) +
            b * (-μ₂ * ∑ i, Real.log (γ₂ i / μ₂)) := by
      have hterm : ∀ i : Fin q,
          -((a * μ₁ + b * μ₂) * Real.log ((a • γ₁ + b • γ₂) i / (a * μ₁ + b * μ₂))) ≤
            (a * -μ₁) * Real.log (γ₁ i / μ₁) + (b * -μ₂) * Real.log (γ₂ i / μ₂) := by
        intro i
        have h1 := neg_mul_log_div_combo_le (hγ₁ i) (hγ₂ i) hμ₁_pos hμ₂_pos ha hb hab
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith
      have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum] at hle
      linarith
    have har₁ : a * (-μ₁ * ∑ i, Real.log (γ₁ i / μ₁)) ≤ a * r₁ :=
      mul_le_mul_of_nonneg_left hr₁ ha
    have hbr₂ : b * (-μ₂ * ∑ i, Real.log (γ₂ i / μ₂)) ≤ b * r₂ :=
      mul_le_mul_of_nonneg_left hr₂ hb
    linarith

private lemma lscAt_negLogPerspective_of_pos {q : ℕ} {γ₀ : EuclideanSpace ℝ (Fin q)} {μ₀ c : ℝ}
    (hμ₀ : 0 < μ₀) (hγ₀ : ∀ i, 0 < γ₀ i)
    (hy : (c : EReal) < negLogPerspective q γ₀ μ₀) :
    ∀ᶠ p : EuclideanSpace ℝ (Fin q) × ℝ in 𝓝 (γ₀, μ₀),
      (c : EReal) < negLogPerspective q p.1 p.2 := by
  rw [negLogPerspective_of_pos hμ₀ hγ₀, EReal.coe_lt_coe_iff] at hy
  let g : EuclideanSpace ℝ (Fin q) × ℝ → ℝ := fun p ↦ -p.2 * ∑ i, Real.log (p.1 i / p.2)
  have hg_cont : ContinuousAt g (γ₀, μ₀) := by
    refine ContinuousAt.mul continuousAt_snd.neg (continuousAt_sum_finset _ _ fun i _ ↦ ?_)
    have hdiv_cont : ContinuousAt (fun p : EuclideanSpace ℝ (Fin q) × ℝ ↦ p.1 i / p.2) (γ₀, μ₀) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) i).continuousAt.comp
        continuousAt_fst).div continuousAt_snd hμ₀.ne'
    exact hdiv_cont.log (div_pos (hγ₀ i) hμ₀).ne'
  have hopen_pos : IsOpen {p : EuclideanSpace ℝ (Fin q) × ℝ | 0 < p.2 ∧ ∀ i, 0 < p.1 i} := by
    change IsOpen
      ({p : EuclideanSpace ℝ (Fin q) × ℝ | 0 < p.2} ∩
        {p : EuclideanSpace ℝ (Fin q) × ℝ | ∀ i, 0 < p.1 i})
    refine (isOpen_lt continuous_const continuous_snd).inter ?_
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) i).comp
        continuous_fst)
  have hmem_pos : ∀ᶠ p : EuclideanSpace ℝ (Fin q) × ℝ in 𝓝 (γ₀, μ₀),
      0 < p.2 ∧ ∀ i, 0 < p.1 i :=
    hopen_pos.eventually_mem ⟨hμ₀, hγ₀⟩
  have hmem_gt : ∀ᶠ p : EuclideanSpace ℝ (Fin q) × ℝ in 𝓝 (γ₀, μ₀), c < g p :=
    (hg_cont.eventually (Ioi_mem_nhds hy)).mono fun _ hp ↦ hp
  refine (hmem_pos.and hmem_gt).mono fun p ⟨⟨hpμ, hpγ⟩, hpg⟩ ↦ ?_
  rw [negLogPerspective_of_pos hpμ hpγ, EReal.coe_lt_coe_iff]
  exact hpg

private lemma lscAt_negLogPerspective_of_pos_zero_coord {q : ℕ} {γ₀ : EuclideanSpace ℝ (Fin q)}
    {μ₀ c : ℝ} (hμ₀ : 0 < μ₀) (i₀ : Fin q) (hi₀ : γ₀ i₀ = 0) :
    ∀ᶠ p : EuclideanSpace ℝ (Fin q) × ℝ in 𝓝 (γ₀, μ₀),
      (c : EReal) < negLogPerspective q p.1 p.2 := by
  let m : ℝ := μ₀ / 2
  have hm : 0 < m := half_pos hμ₀
  let M : ℝ := μ₀ + 1
  let U : Fin q → ℝ := fun j ↦ |γ₀ j| + 1
  have hU_pos : ∀ j, 0 < U j := fun j ↦ by positivity
  let L : Fin q → ℝ := fun j ↦ max 0 (Real.log (U j / m))
  have hL_nn : ∀ j, 0 ≤ L j := fun j ↦ le_max_left 0 _
  let B : ℝ := ∑ j : Fin q, M * L j
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hL_nn j)
  let K : ℝ := (|c| + B + 1) / m
  let δ : ℝ := m * Real.exp (-K)
  have hδ : 0 < δ := mul_pos hm (Real.exp_pos _)
  have h1 : ∀ᶠ p : EuclideanSpace ℝ (Fin q) × ℝ in 𝓝 (γ₀, μ₀), m < p.2 :=
    (isOpen_lt continuous_const continuous_snd).eventually_mem (half_lt_self hμ₀)
  have h2 : ∀ᶠ p : EuclideanSpace ℝ (Fin q) × ℝ in 𝓝 (γ₀, μ₀), p.2 < M :=
    (isOpen_lt continuous_snd continuous_const).eventually_mem (lt_add_one μ₀)
  have h3 : ∀ᶠ p : EuclideanSpace ℝ (Fin q) × ℝ in 𝓝 (γ₀, μ₀), ∀ j, p.1 j < U j := by
    rw [eventually_all]
    intro j
    exact (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) j).comp continuous_fst)
      continuous_const).eventually_mem (lt_of_le_of_lt (le_abs_self (γ₀ j)) (lt_add_one _))
  have h4 : ∀ᶠ p : EuclideanSpace ℝ (Fin q) × ℝ in 𝓝 (γ₀, μ₀), p.1 i₀ < δ :=
    (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) i₀).comp continuous_fst)
      continuous_const).eventually_mem (by simpa [hi₀] using hδ)
  refine (h1.and (h2.and (h3.and h4))).mono fun p ⟨hm_lt, hpM, hpU, hpi₀⟩ ↦ ?_
  have hpμ : 0 < p.2 := hm.trans hm_lt
  by_cases hpγ : ∀ j, 0 < p.1 j
  · rw [negLogPerspective_of_pos hpμ hpγ, EReal.coe_lt_coe_iff]
    have hterm_ge : ∀ j : Fin q, -(M * L j) ≤ -(p.2 * Real.log (p.1 j / p.2)) := by
      intro j
      have hdiv_le : p.1 j / p.2 ≤ U j / m :=
        div_le_div₀ (hU_pos j).le (hpU j).le hm hm_lt.le
      have hlog_le : Real.log (p.1 j / p.2) ≤ L j :=
        (Real.log_le_log (div_pos (hpγ j) hpμ) hdiv_le).trans (le_max_right 0 _)
      have hmul_le : p.2 * Real.log (p.1 j / p.2) ≤ M * L j := by
        calc
          p.2 * Real.log (p.1 j / p.2) ≤ p.2 * L j := mul_le_mul_of_nonneg_left hlog_le hpμ.le
          _ ≤ M * L j := mul_le_mul_of_nonneg_right hpM.le (hL_nn j)
      linarith
    have herase_ge : -B ≤ ∑ j ∈ Finset.univ.erase i₀, -(p.2 * Real.log (p.1 j / p.2)) := by
      have hsum1 : ∑ j ∈ Finset.univ.erase i₀, -(M * L j) ≤
          ∑ j ∈ Finset.univ.erase i₀, -(p.2 * Real.log (p.1 j / p.2)) :=
        Finset.sum_le_sum fun j _ ↦ hterm_ge j
      have hsum2 : ∑ j ∈ Finset.univ.erase i₀, M * L j ≤ B :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i₀ Finset.univ)
          fun j _ _ ↦ mul_nonneg (by positivity) (hL_nn j)
      rw [Finset.sum_neg_distrib] at hsum1
      linarith
    have hi₀_lt : p.1 i₀ / p.2 < Real.exp (-K) := by
      have hdiv1 : p.1 i₀ / p.2 < δ / p.2 := div_lt_div_of_pos_right hpi₀ hpμ
      have hdiv2 : δ / p.2 ≤ δ / m := div_le_div_of_nonneg_left hδ.le hm hm_lt.le
      have hcancel : δ / m = Real.exp (-K) := by dsimp [δ]; field_simp [hm.ne']
      linarith
    have hlog_i₀ : Real.log (p.1 i₀ / p.2) < -K :=
      (Real.log_lt_iff_lt_exp (div_pos (hpγ i₀) hpμ)).2 hi₀_lt
    have hK_pos : 0 < K := by positivity
    have hi₀_gt : |c| + B + 1 < -(p.2 * Real.log (p.1 i₀ / p.2)) := by
      have h1' : m * K < p.2 * (-Real.log (p.1 i₀ / p.2)) :=
        mul_lt_mul'' hm_lt (by linarith) hm.le hK_pos.le
      have hmK : m * K = |c| + B + 1 := by dsimp [K]; field_simp [hm.ne']
      linarith
    have hsplit : ∑ j : Fin q, -(p.2 * Real.log (p.1 j / p.2)) =
        -(p.2 * Real.log (p.1 i₀ / p.2)) +
          ∑ j ∈ Finset.univ.erase i₀, -(p.2 * Real.log (p.1 j / p.2)) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ -(p.2 * Real.log (p.1 j / p.2)))
        (Finset.mem_univ i₀)).symm
    have htot : |c| + 1 < ∑ j : Fin q, -(p.2 * Real.log (p.1 j / p.2)) := by linarith
    rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    linarith [le_abs_self c]
  · rw [negLogPerspective_of_pos_not_pos hpμ hpγ]
    exact EReal.coe_lt_top c

private lemma lscAt_negLogPerspective_of_zero_nonneg {q : ℕ} {γ₀ : EuclideanSpace ℝ (Fin q)}
    {c : ℝ} (hγ₀_nn : ∀ i, 0 ≤ γ₀ i) (hy : (c : EReal) < negLogPerspective q γ₀ 0) :
    ∀ᶠ p : EuclideanSpace ℝ (Fin q) × ℝ in 𝓝 (γ₀, 0),
      (c : EReal) < negLogPerspective q p.1 p.2 := by
  rw [negLogPerspective_zero, VariationalAnalysis.charIndicator_of_mem hγ₀_nn,
    ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hy
  have hc_pos : 0 < -c := neg_pos.2 hy
  let U : Fin q → ℝ := fun i ↦ |γ₀ i| + 1
  have hU_ge : ∀ i, 1 ≤ U i := fun i ↦ le_add_of_nonneg_of_le (abs_nonneg _) le_rfl
  have hU_pos : ∀ i, 0 < U i := fun i ↦ zero_lt_one.trans_le (hU_ge i)
  let S : ℝ := ∑ i : Fin q, Real.log (U i)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (hU_ge i)
  let D : ℝ := 2 * ((q : ℝ) + S + 1)
  have hD_pos : 0 < D := by positivity
  let δ : ℝ := min 1 ((-c / (2 * D)) ^ 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (sq_pos_of_pos (div_pos hc_pos (by positivity)))
  have h1 : ∀ᶠ p : EuclideanSpace ℝ (Fin q) × ℝ in 𝓝 (γ₀, 0), p.2 < δ :=
    (isOpen_lt continuous_snd continuous_const).eventually_mem hδ_pos
  have h2 : ∀ᶠ p : EuclideanSpace ℝ (Fin q) × ℝ in 𝓝 (γ₀, 0), ∀ i, p.1 i < U i := by
    rw [eventually_all]
    intro i
    exact (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) i).comp continuous_fst)
      continuous_const).eventually_mem (lt_of_le_of_lt (le_abs_self (γ₀ i)) (lt_add_one _))
  refine (h1.and h2).mono fun p ⟨hpδ, hpU⟩ ↦ ?_
  rcases lt_trichotomy p.2 0 with hp_neg | hp_zero | hp_pos
  · rw [negLogPerspective_of_neg p.1 hp_neg]; exact EReal.coe_lt_top c
  · rw [hp_zero, negLogPerspective_zero]
    exact lt_of_lt_of_le (by simpa using hy) (VariationalAnalysis.charIndicator_nonneg _ p.1)
  · by_cases hpγ : ∀ i, 0 < p.1 i
    · rw [negLogPerspective_of_pos hp_pos hpγ, EReal.coe_lt_coe_iff]
      have hp_le_one : p.2 ≤ 1 := hpδ.le.trans (min_le_left 1 _)
      have hp_le_sqrt : p.2 ≤ Real.sqrt p.2 :=
        Real.le_sqrt_of_sq_le (by nlinarith [hp_pos.le])
      have hterm_le : ∀ i : Fin q,
          p.2 * Real.log (p.1 i / p.2) ≤ p.2 * Real.log (U i) + 2 * Real.sqrt p.2 := by
        intro i
        rw [Real.log_div (hpγ i).ne' hp_pos.ne', mul_sub]
        have h1' : p.2 * Real.log (p.1 i) ≤ p.2 * Real.log (U i) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (hpγ i) (hpU i).le) hp_pos.le
        have h2' : -2 * Real.sqrt p.2 ≤ p.2 * Real.log p.2 := mul_log_ge_neg_two_sqrt hp_pos
        linarith
      have hsum_le : p.2 * ∑ i : Fin q, Real.log (p.1 i / p.2) ≤ D * Real.sqrt p.2 := by
        rw [Finset.mul_sum]
        calc
          ∑ i : Fin q, p.2 * Real.log (p.1 i / p.2)
              ≤ ∑ i : Fin q, (p.2 * Real.log (U i) + 2 * Real.sqrt p.2) :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = p.2 * S + 2 * (q : ℝ) * Real.sqrt p.2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            ring
          _ ≤ Real.sqrt p.2 * S + 2 * (q : ℝ) * Real.sqrt p.2 := by
            gcongr
          _ = (S + 2 * (q : ℝ)) * Real.sqrt p.2 := by ring
          _ ≤ D * Real.sqrt p.2 := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            dsimp [D]
            have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
            linarith
      have hsqrt_lt : Real.sqrt p.2 < -c / (2 * D) := by
        rw [Real.sqrt_lt' (by positivity)]
        exact hpδ.trans_le (min_le_right 1 _)
      have hD_sqrt_lt : D * Real.sqrt p.2 < -c / 2 := by
        have hmul := mul_lt_mul_of_pos_left hsqrt_lt hD_pos
        have hcancel : D * (-c / (2 * D)) = -c / 2 := by field_simp [hD_pos.ne']
        rwa [hcancel] at hmul
      linarith
    · rw [negLogPerspective_of_pos_not_pos hp_pos hpγ]
      exact EReal.coe_lt_top c

/-- Joint lower semicontinuity of `negLogPerspective q` on `EuclideanSpace ℝ (Fin q) × ℝ`. -/
theorem lowerSemicontinuous_negLogPerspective {q : ℕ} :
    LowerSemicontinuous
      (fun p : EuclideanSpace ℝ (Fin q) × ℝ ↦ negLogPerspective q p.1 p.2) := by
  rintro ⟨γ₀, μ₀⟩ y hy
  induction y with
  | bot =>
    exact Filter.Eventually.of_forall fun p ↦
      bot_lt_iff_ne_bot.2 (negLogPerspective_ne_bot q p.1 p.2)
  | top =>
    exact absurd hy not_top_lt
  | coe c =>
    rcases lt_or_ge μ₀ 0 with hμ₀_neg | hμ₀_nn
    · refine (isOpen_lt continuous_snd continuous_const).eventually_mem hμ₀_neg |>.mono
        fun p hp ↦ ?_
      dsimp only
      rw [negLogPerspective_of_neg p.1 hp]
      exact EReal.coe_lt_top c
    · by_cases hγ₀_nn : ∀ i, 0 ≤ γ₀ i
      · rcases eq_or_lt_of_le hμ₀_nn with rfl | hμ₀_pos
        · exact lscAt_negLogPerspective_of_zero_nonneg hγ₀_nn hy
        · by_cases hγ₀_pos : ∀ i, 0 < γ₀ i
          · exact lscAt_negLogPerspective_of_pos hμ₀_pos hγ₀_pos hy
          · push Not at hγ₀_pos
            obtain ⟨i₀, hi₀_le⟩ := hγ₀_pos
            have hi₀_eq : γ₀ i₀ = 0 := le_antisymm hi₀_le (hγ₀_nn i₀)
            exact lscAt_negLogPerspective_of_pos_zero_coord hμ₀_pos i₀ hi₀_eq
      · push Not at hγ₀_nn
        obtain ⟨i₀, hi₀_neg⟩ := hγ₀_nn
        have hopen : IsOpen {p : EuclideanSpace ℝ (Fin q) × ℝ | p.1 i₀ < 0} :=
          isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) i₀).comp continuous_fst)
            continuous_const
        refine (hopen.eventually_mem hi₀_neg).mono fun p (hp : p.1 i₀ < 0) ↦ ?_
        dsimp only
        rcases lt_trichotomy p.2 0 with hp_neg | hp_zero | hp_pos
        · rw [negLogPerspective_of_neg p.1 hp_neg]; exact EReal.coe_lt_top c
        · have hnot : ¬ ∀ i, 0 ≤ p.1 i := fun h ↦ not_le_of_gt hp (h i₀)
          rw [hp_zero, negLogPerspective_zero, VariationalAnalysis.charIndicator_of_notMem hnot]
          exact EReal.coe_lt_top c
        · have hnot : ¬ ∀ i, 0 < p.1 i := fun h ↦ not_lt_of_gt hp (h i₀)
          rw [negLogPerspective_of_pos_not_pos hp_pos hnot]
          exact EReal.coe_lt_top c

/-- Convexity of the real epigraph of `logBarrier q μ` for `0 ≤ μ`. -/
theorem convex_epigraph_logBarrier {q : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin q) × ℝ | logBarrier q μ p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have hcomb := convex_epigraph_negLogPerspective (q := q)
    (x := ((p₁.1, μ), p₁.2)) (y := ((p₂.1, μ), p₂.2)) hp₁ hp₂ ha hb hab
  have hμ_eq : a * μ + b * μ = μ := by linear_combination μ * hab
  rcases eq_or_lt_of_le hμ with rfl | _
  · simpa [logBarrier_def] using hcomb
  · simpa [logBarrier_def, hμ_eq] using hcomb

/-- Lower semicontinuity of `logBarrier q μ` on `EuclideanSpace ℝ (Fin q)` for `0 ≤ μ`. -/
theorem lowerSemicontinuous_logBarrier {q : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    LowerSemicontinuous (logBarrier q μ) := by
  rcases eq_or_lt_of_le hμ with rfl | _
  · exact lowerSemicontinuous_negLogPerspective.comp (continuous_id.prodMk continuous_const)
  · exact lowerSemicontinuous_negLogPerspective.comp (continuous_id.prodMk continuous_const)

end ConvexityAndLSC

/-! ### Level Compactness, 1-Coercivity, and Lemma 2 -/

section CoercivityAndLevelCompactness

/-- A function `f : E → EReal` is *level compact* if all of its real sublevel sets
`{x | f x ≤ (c : EReal)}` are closed and bounded. -/
def IsLevelCompact {E : Type*} [TopologicalSpace E] [Bornology E] (f : E → EReal) : Prop :=
  (∀ c : ℝ, IsClosed {x | f x ≤ (c : EReal)}) ∧
    (∀ c : ℝ, Bornology.IsBounded {x | f x ≤ (c : EReal)})

/-- Definitional unfolding of `IsLevelCompact`. -/
theorem isLevelCompact_def {E : Type*} [TopologicalSpace E] [Bornology E] (f : E → EReal) :
    IsLevelCompact f ↔
      (∀ c : ℝ, IsClosed {x | f x ≤ (c : EReal)}) ∧
        (∀ c : ℝ, Bornology.IsBounded {x | f x ≤ (c : EReal)}) :=
  Iff.rfl

/-- Logical characterization of `IsLevelCompact`. -/
theorem isLevelCompact_iff {E : Type*} [TopologicalSpace E] [Bornology E] {f : E → EReal} :
    IsLevelCompact f ↔
      (∀ c : ℝ, IsClosed {x | f x ≤ (c : EReal)}) ∧
        (∀ c : ℝ, Bornology.IsBounded {x | f x ≤ (c : EReal)}) :=
  Iff.rfl

/-- In a proper pseudo-metric space, every real sublevel set of a level-compact function is
compact. -/
theorem IsLevelCompact.isCompact_sublevel {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {f : E → EReal} (hf : IsLevelCompact f) (c : ℝ) :
    IsCompact {x | f x ≤ (c : EReal)} :=
  Metric.isCompact_of_isClosed_isBounded (hf.1 c) (hf.2 c)

/-- A function `f : E → EReal` on a normed additive group is *1-coercive* if it grows at least
linearly at infinity: there exist `α > 0` and `M > 0` such that `((α * ‖x‖ : ℝ) : EReal) ≤ f x`
whenever `M ≤ ‖x‖`. -/
def IsOneCoercive {E : Type*} [NormedAddCommGroup E] (f : E → EReal) : Prop :=
  ∃ α > 0, ∃ M > 0, ∀ x : E, M ≤ ‖x‖ → ((α * ‖x‖ : ℝ) : EReal) ≤ f x

/-- Definitional unfolding of `IsOneCoercive`. -/
theorem isOneCoercive_def {E : Type*} [NormedAddCommGroup E] (f : E → EReal) :
    IsOneCoercive f ↔
      ∃ α > 0, ∃ M > 0, ∀ x : E, M ≤ ‖x‖ → ((α * ‖x‖ : ℝ) : EReal) ≤ f x :=
  Iff.rfl

/-- Logical characterization of `IsOneCoercive`. -/
theorem isOneCoercive_iff {E : Type*} [NormedAddCommGroup E] {f : E → EReal} :
    IsOneCoercive f ↔
      ∃ α > 0, ∃ M > 0, ∀ x : E, M ≤ ‖x‖ → ((α * ‖x‖ : ℝ) : EReal) ≤ f x :=
  Iff.rfl

/-- Equivalently, `f` is 1-coercive if and only if
`0 < Filter.liminf (fun x : E ↦ ((‖x‖⁻¹ : ℝ) : EReal) * f x) (Filter.comap norm Filter.atTop)`. -/
theorem isOneCoercive_iff_liminf {E : Type*} [NormedAddCommGroup E] (f : E → EReal) :
    IsOneCoercive f ↔
      (0 : EReal) <
        Filter.liminf (fun x : E ↦ ((‖x‖⁻¹ : ℝ) : EReal) * f x)
          (Filter.comap norm Filter.atTop) := by
  constructor
  · rintro ⟨α, hα, M, hM, htail⟩
    have hev : ∀ᶠ x : E in Filter.comap norm Filter.atTop,
        (α : EReal) ≤ ((‖x‖⁻¹ : ℝ) : EReal) * f x := by
      refine Filter.eventually_comap.2 (Filter.eventually_atTop.2 ⟨M, fun r hr x hrx ↦ ?_⟩)
      have hx_pos : 0 < ‖x‖ := hM.trans_le (hrx ▸ hr)
      have hfx : ((α * ‖x‖ : ℝ) : EReal) ≤ f x := htail x (hrx ▸ hr)
      have hmul := mul_le_mul_of_nonneg_left hfx (EReal.coe_nonneg.2 (inv_pos.2 hx_pos).le)
      have hcancel : ((‖x‖⁻¹ : ℝ) : EReal) * ((α * ‖x‖ : ℝ) : EReal) = (α : EReal) := by
        rw [← EReal.coe_mul]
        congr 1
        field_simp [hx_pos.ne']
      rwa [hcancel] at hmul
    exact (EReal.coe_pos.2 hα).trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hev)
  · intro hlim
    set L : EReal :=
      Filter.liminf (fun x : E ↦ ((‖x‖⁻¹ : ℝ) : EReal) * f x) (Filter.comap norm Filter.atTop)
    let α : ℝ := if L = ⊤ then 1 else L.toReal / 2
    have hα_pos : 0 < α := by
      by_cases hL : L = ⊤
      · simp [α, hL]
      · have hL_pos : 0 < L.toReal := EReal.toReal_pos hlim hL
        simp [α, hL, half_pos hL_pos]
    have hα_lt : (α : EReal) < L := by
      by_cases hL : L = ⊤
      · dsimp [α]
        rw [ite_eq_left hL, hL]
        exact EReal.coe_lt_top 1
      · have hL_ne_bot : L ≠ ⊥ := ne_bot_of_gt hlim
        have hL_pos : 0 < L.toReal := EReal.toReal_pos hlim hL
        have hlt : L.toReal / 2 < L.toReal := half_lt_self hL_pos
        simpa [α, hL, EReal.coe_toReal hL hL_ne_bot] using (EReal.coe_lt_coe_iff.2 hlt)
    have hev := Filter.eventually_lt_of_lt_liminf hα_lt
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 (Filter.eventually_comap.1 hev)
    refine ⟨α, hα_pos, max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1), fun x hx ↦ ?_⟩
    have hx_M₀ : M₀ ≤ ‖x‖ := (le_max_left M₀ 1).trans hx
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one ((le_max_right M₀ 1).trans hx)
    have hlt_x : (α : EReal) < ((‖x‖⁻¹ : ℝ) : EReal) * f x := hM₀ ‖x‖ hx_M₀ x rfl
    have hmul := mul_le_mul_of_nonneg_left hlt_x.le (EReal.coe_nonneg.2 hx_pos.le)
    have hleft : (‖x‖ : EReal) * (α : EReal) = ((α * ‖x‖ : ℝ) : EReal) := by
      rw [← EReal.coe_mul, mul_comm]
    have hright : (‖x‖ : EReal) * (((‖x‖⁻¹ : ℝ) : EReal) * f x) = f x := by
      induction hfx : f x with
      | bot =>
        rw [EReal.coe_mul_bot_of_pos (inv_pos.2 hx_pos), EReal.coe_mul_bot_of_pos hx_pos]
      | top =>
        rw [EReal.coe_mul_top_of_pos (inv_pos.2 hx_pos), EReal.coe_mul_top_of_pos hx_pos]
      | coe r =>
        rw [← EReal.coe_mul, ← EReal.coe_mul]
        congr 1
        field_simp [hx_pos.ne']
    rwa [hleft, hright] at hmul

/-- On a proper normed additive group, a lower semicontinuous 1-coercive function that never
takes `⊥` admits a global affine lower bound `((α * ‖x‖ + β : ℝ) : EReal) ≤ f x` with
`α > 0`. -/
theorem IsOneCoercive.linear_lower_bound {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → EReal} (hf : IsOneCoercive f) (hbot : ∀ x, f x ≠ ⊥)
    (hlsc : LowerSemicontinuous f) :
    ∃ α > 0, ∃ β : ℝ, ∀ x : E, ((α * ‖x‖ + β : ℝ) : EReal) ≤ f x := by
  obtain ⟨α, hα, M, hM, htail⟩ := hf
  obtain ⟨x₀, _, hx₀_min⟩ :=
    (hlsc.lowerSemicontinuousOn (Metric.closedBall (0 : E) M)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hM.le⟩ (isCompact_closedBall (0 : E) M)
  let b : ℝ := min 0 (f x₀).toReal
  have hb_nonpos : b ≤ 0 := min_le_left 0 _
  have hb_le : (b : EReal) ≤ f x₀ := by
    by_cases hx₀_top : f x₀ = ⊤
    · simp [hx₀_top]
    · exact (EReal.coe_le_coe_iff.2 (min_le_right 0 _)).trans_eq
        (EReal.coe_toReal hx₀_top (hbot x₀))
  refine ⟨α, hα, b - α * M, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ M
  · have hx_mem : x ∈ Metric.closedBall (0 : E) M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hfx : (b : EReal) ≤ f x := hb_le.trans (hx₀_min hx_mem)
    have hlin : α * ‖x‖ + (b - α * M) ≤ b := by nlinarith
    exact (EReal.coe_le_coe_iff.2 hlin).trans hfx
  · have hM_le : M ≤ ‖x‖ := le_of_not_ge hx
    have hlin : α * ‖x‖ + (b - α * M) ≤ α * ‖x‖ := by nlinarith
    exact (EReal.coe_le_coe_iff.2 hlin).trans (htail x hM_le)

/-- Every lower semicontinuous 1-coercive function that never takes `⊥` is level compact. -/
theorem IsOneCoercive.isLevelCompact {E : Type*} [NormedAddCommGroup E]
    {f : E → EReal} (hf : IsOneCoercive f) (hbot : ∀ x, f x ≠ ⊥)
    (hlsc : LowerSemicontinuous f) :
    IsLevelCompact f := by
  refine ⟨fun c ↦ hlsc.isClosed_preimage (c : EReal), fun c ↦ ?_⟩
  obtain ⟨α, hα, M, hM, htail⟩ := hf
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := max M ((c + 1) / α))).subset
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hlt
  have hM_le : M ≤ ‖x‖ := (le_max_left M _).trans hlt.le
  have hc_lt : (c + 1) / α < ‖x‖ := (le_max_right M _).trans_lt hlt
  have hfx : ((α * ‖x‖ : ℝ) : EReal) ≤ f x := htail x hM_le
  have hx_le : f x ≤ (c : EReal) := hx
  have hx_top : f x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top c) hx_le
  rw [← EReal.coe_toReal hx_top (hbot x), EReal.coe_le_coe_iff] at hfx hx_le
  have hlt' : c + 1 < α * ‖x‖ := (div_lt_iff₀' hα).1 hc_lt
  linarith

/-- For `μ > 0` and any lower semicontinuous, 1-coercive function
`R : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EReal` that never takes `⊥`,
the sum `(β, γ) ↦ logBarrier q μ γ + R (β, γ)` is level compact. -/
theorem isLevelCompact_logBarrier_add {p q : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {R : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_coer : IsOneCoercive R) :
    IsLevelCompact (fun w ↦ logBarrier q μ w.2 + R w) := by
  let E := EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)
  let F : E → EReal := fun w ↦ logBarrier q μ w.2 + R w
  have hF_bot : ∀ w, F w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.2 ⟨logBarrier_ne_bot q μ w.2, hR_bot w⟩
  have hF_lsc : LowerSemicontinuous F :=
    lowerSemicontinuous_ereal_add ((lowerSemicontinuous_logBarrier hμ.le).comp continuous_snd)
      hR_lsc (fun w ↦ logBarrier_ne_bot q μ w.2) hR_bot
  obtain ⟨α, hα, b, hR_lin⟩ := hR_coer.linear_lower_bound hR_bot hR_lsc
  let Q : ℝ := (q : ℝ) + 1
  have hQ_ge : 1 ≤ Q := le_add_of_nonneg_of_le (Nat.cast_nonneg q) le_rfl
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ_ge
  let a : ℝ := α / (2 * Q)
  have ha : 0 < a := div_pos hα (by positivity)
  let C₀ : ℝ := μ * (1 + Real.log a)
  let β : ℝ := b + (q : ℝ) * C₀
  have hF_lin : ∀ w : E, ((a * ‖w‖ + β : ℝ) : EReal) ≤ F w := by
    rintro ⟨u, γ⟩
    by_cases hγ : ∀ i, 0 < γ i
    · have hlog_le : ∀ i : Fin q, C₀ - a * γ i ≤ -(μ * Real.log (γ i / μ)) := by
        intro i
        have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha (hγ i)) hμ)
        have hdiv : γ i / μ = (a * γ i / μ) / a := by field_simp [ha.ne']
        have h1 : Real.log (γ i / μ) ≤ a * γ i / μ - 1 - Real.log a := by
          rw [hdiv, Real.log_div (div_pos (mul_pos ha (hγ i)) hμ).ne' ha.ne']
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 hμ.le
        have hcancel : μ * (a * γ i / μ - 1 - Real.log a) = a * γ i - C₀ := by
          dsimp [C₀]
          field_simp [hμ.ne']
          ring
        linarith
      have hsum_ge : (q : ℝ) * C₀ - a * ∑ i : Fin q, γ i ≤
          -μ * ∑ i : Fin q, Real.log (γ i / μ) := by
        have h1 : ∑ i : Fin q, (C₀ - a * γ i) ≤ ∑ i : Fin q, -(μ * Real.log (γ i / μ)) :=
          Finset.sum_le_sum fun i _ ↦ hlog_le i
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum] at h1
        linarith
      have hγ_sum_le : ∑ i : Fin q, γ i ≤ (q : ℝ) * ‖γ‖ :=
        sum_le_card_mul_norm_of_nonneg fun i ↦ (hγ i).le
      have hγ_le_w : ‖γ‖ ≤ ‖(u, γ)‖ := le_max_right _ _
      have hreal_le : a * ‖(u, γ)‖ + β ≤
          -μ * ∑ i : Fin q, Real.log (γ i / μ) + α * ‖(u, γ)‖ + b := by
        have h1 : a * ∑ i : Fin q, γ i ≤ (α / 2) * ‖(u, γ)‖ := by
          have hq_le : (q : ℝ) * ‖γ‖ ≤ Q * ‖(u, γ)‖ := by
            have h1' : (q : ℝ) * ‖γ‖ ≤ (q : ℝ) * ‖(u, γ)‖ :=
              mul_le_mul_of_nonneg_left hγ_le_w (Nat.cast_nonneg q)
            have h2' : (q : ℝ) * ‖(u, γ)‖ ≤ Q * ‖(u, γ)‖ :=
              mul_le_mul_of_nonneg_right (by dsimp [Q]; linarith) (norm_nonneg _)
            exact h1'.trans h2'
          have hmul := mul_le_mul_of_nonneg_left (hγ_sum_le.trans hq_le) ha.le
          have hcancel : a * (Q * ‖(u, γ)‖) = (α / 2) * ‖(u, γ)‖ := by
            dsimp [a]
            field_simp [hQ_pos.ne']
          rwa [hcancel] at hmul
        have h2 : a * ‖(u, γ)‖ ≤ (α / 2) * ‖(u, γ)‖ := by
          have ha_le : a ≤ α / 2 := by
            dsimp [a]
            rw [div_le_div_iff₀ (by positivity) two_pos]
            nlinarith
          exact mul_le_mul_of_nonneg_right ha_le (norm_nonneg _)
        change a * ‖(u, γ)‖ + (b + (q : ℝ) * C₀) ≤
          -μ * ∑ i : Fin q, Real.log (γ i / μ) + α * ‖(u, γ)‖ + b
        linarith
      have hR_w := hR_lin (u, γ)
      have hlb_w : logBarrier q μ γ = ((-μ * ∑ i, Real.log (γ i / μ) : ℝ) : EReal) :=
        logBarrier_of_pos hμ hγ
      calc
        ((a * ‖(u, γ)‖ + β : ℝ) : EReal)
            ≤ ((-μ * ∑ i : Fin q, Real.log (γ i / μ) + α * ‖(u, γ)‖ + b : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 hreal_le
        _ = ((-μ * ∑ i : Fin q, Real.log (γ i / μ) : ℝ) : EReal) +
              ((α * ‖(u, γ)‖ + b : ℝ) : EReal) := by
          rw [← EReal.coe_add, add_assoc]
        _ ≤ logBarrier q μ γ + R (u, γ) := by
          rw [hlb_w]
          exact add_le_add le_rfl hR_w
    · have htop : F (u, γ) = ⊤ := by
        dsimp [F]
        rw [logBarrier_of_pos_not_pos hμ hγ, EReal.top_add_of_ne_bot (hR_bot (u, γ))]
      rw [htop]
      exact le_top
  have hF_coer : IsOneCoercive F := by
    let α' : ℝ := a / 2
    have hα' : 0 < α' := half_pos ha
    let M : ℝ := max 1 (-β / α')
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    refine ⟨α', hα', M, hM, fun w hw ↦ ?_⟩
    have h1 : -β / α' ≤ ‖w‖ := (le_max_right 1 _).trans hw
    have h2 : -β ≤ α' * ‖w‖ := (div_le_iff₀' hα').1 h1
    have ha_eq : a = 2 * α' := by dsimp [α']; ring
    have h0 : 0 ≤ α' * ‖w‖ := mul_nonneg hα'.le (norm_nonneg w)
    have h3 : α' * ‖w‖ ≤ a * ‖w‖ + β := by rw [ha_eq]; linarith
    exact (EReal.coe_le_coe_iff.2 h3).trans (hF_lin w)
  exact hF_coer.isLevelCompact hF_bot hF_lsc

/-- Non-vacuity witness: on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`, the norm
potential `w ↦ (‖w‖ : EReal)` is lower semicontinuous and 1-coercive, so adding `logBarrier 2 1`
produces a level-compact functional with compact sublevels. -/
theorem exists_logBarrier_add_levelCompact_witness :
    ∃ R : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EReal,
      (∀ w, R w ≠ ⊥) ∧ LowerSemicontinuous R ∧ IsOneCoercive R ∧
        IsLevelCompact (fun w ↦ logBarrier 2 1 w.2 + R w) ∧
        ∀ c : ℝ, IsCompact {w | logBarrier 2 1 w.2 + R w ≤ (c : EReal)} := by
  let R : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EReal := fun w ↦ (‖w‖ : EReal)
  have hbot : ∀ w, R w ≠ ⊥ := fun w ↦ EReal.coe_ne_bot ‖w‖
  have hlsc : LowerSemicontinuous R :=
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous
  have hcoer : IsOneCoercive R :=
    ⟨1, zero_lt_one, 1, zero_lt_one, fun w _ ↦ by simp [R]⟩
  have hlc := isLevelCompact_logBarrier_add (p := 2) (q := 2) zero_lt_one hbot hlsc hcoer
  exact ⟨R, hbot, hlsc, hcoer, hlc, fun c ↦ hlc.isCompact_sublevel c⟩

end CoercivityAndLevelCompactness

end Papers.arxiv_2209_10575
