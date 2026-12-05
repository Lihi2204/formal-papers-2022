module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Mohammad Mehrabi, "GRASP: A
   Goodness-of-Fit Test for Classification Learning", arXiv:2209.02064 (v1),
   https://arxiv.org/abs/2209.02064. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02064.Defs
import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.EReal.BigOperators
import Papers.arxiv_2209_02064.DivergenceAndSampling

/-!
# Section 5 Optimization, Frank–Wolfe Gradients, and Errata (`arXiv:2209.02064v1`)

This module formalizes Section 5 and Appendix B of Javanmard and Mehrabi, *GRASP: A
Goodness-of-Fit Test for Classification Learning* (`arXiv:2209.02064v1`):

* **Convexity & Frank–Wolfe feasibility**: `convex_fDivBall`, `frankWolfeStep_mem_fDivBall`,
  `frankWolfeStep_mem_fDivBallPos`, `convexOn_objFinite`, `convexOn_objAsym`.
* **Proposition 10 (`propo: linear-f`) & Appendix B**: weak duality
  (`propo_linear_f_weak_duality`), corrected KKT sufficiency
  (`propo_linear_f_corrected_sufficient`), Slater saddle-point and strong duality
  (`propo_linear_f_saddle_of_slater`, `propo_linear_f_strong_duality`,
  `propo_linear_f_strong_duality_pos_lam`), and counterexamples
  (`erratum_propo_linear_f_counterexample`, `erratum_appendixB_dual_counterexample`).
* **Frank–Wolfe gradients, gaps, & Section 5 / Example 1 errata**: `hasDerivAt_objAsym_coord`,
  `hasFDerivAt_objAsym`, `hasDerivAt_objFinite_coord`, `hasFDerivAt_objFinite`,
  `frankWolfe_gap_objFinite`, `frankWolfe_gap_objAsym`, `erratum_grad_asym_missing_sq`,
  `erratum_grad_finite_missing_sq`, `erratum_alg4_return_extra_sq`, `erratum_alg5_return_extra_sq`,
  `fDivBall_zero_eq_singleton`, `uAsym_zero_eq`, `uFinite_zero_eq`,
  `erratum_example1_uFinite_zero`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2209_02064

open MeasureTheory Set Filter
open scoped Topology BigOperators

public section

/-! ### Section 1: Convexity and Frank–Wolfe Feasibility -/

private lemma convexOn_avg_fDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici (0 : ℝ)) f)
    {L : ℕ} {p q : Fin L → ℝ} (hp : ∀ ℓ, 0 ≤ p ℓ) (hq : ∀ ℓ, 0 ≤ q ℓ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (a • p + b • q) ℓ) ≤
      a * ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * p ℓ)) +
        b * ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * q ℓ)) := by
  have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hsum : ∑ ℓ : Fin L, f ((L : ℝ) * (a • p + b • q) ℓ) ≤
      a * ∑ ℓ, f ((L : ℝ) * p ℓ) + b * ∑ ℓ, f ((L : ℝ) * q ℓ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have h := hf.2 (mul_nonneg hL (hp ℓ)) (mul_nonneg hL (hq ℓ)) ha hb hab
    simpa [smul_eq_mul, mul_add, mul_left_comm] using h
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hL)
  linarith [show (L : ℝ)⁻¹ * (a * ∑ ℓ, f ((L : ℝ) * p ℓ) + b * ∑ ℓ, f ((L : ℝ) * q ℓ)) =
    a * ((L : ℝ)⁻¹ * ∑ ℓ, f ((L : ℝ) * p ℓ)) +
      b * ((L : ℝ)⁻¹ * ∑ ℓ, f ((L : ℝ) * q ℓ)) by ring]

/-- The $f$-divergence ball `fDivBall f L τ` is convex whenever `f` is convex on `[0, ∞)`. -/
theorem convex_fDivBall {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) (L : ℕ) (τ : ℝ) :
    Convex ℝ (fDivBall f L τ) := by
  intro p hp q hq a b ha hb hab
  rw [mem_fDivBall_iff] at hp hq ⊢
  refine ⟨fun ℓ => add_nonneg (mul_nonneg ha (hp.1 ℓ)) (mul_nonneg hb (hq.1 ℓ)), ?_, ?_⟩
  · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.2.1, hq.2.1, hab]
  · linarith [convexOn_avg_fDiv hf hp.1 hq.1 ha hb hab,
      add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha) (mul_le_mul_of_nonneg_left hq.2.2 hb),
      show a * τ + b * τ = τ by rw [← add_mul, hab, one_mul]]

/-- A Frank–Wolfe step `γ q + (1 - γ) p` with `γ ∈ [0, 1]` preserves `fDivBall f L τ`. -/
theorem frankWolfeStep_mem_fDivBall {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici (0 : ℝ)) f)
    {L : ℕ} {τ : ℝ} {p q : Fin L → ℝ} (hp : p ∈ fDivBall f L τ) (hq : q ∈ fDivBall f L τ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    frankWolfeStep γ p q ∈ fDivBall f L τ := by
  have hstep : frankWolfeStep γ p q = γ • q + (1 - γ) • p := by
    ext ℓ; simp [frankWolfeStep_apply, smul_eq_mul]
  rw [hstep]
  exact convex_fDivBall hf L τ hq hp hγ0 (sub_nonneg.mpr hγ1) (add_sub_cancel γ 1)

/-- A Frank–Wolfe step with `γ ∈ [0, 1)` from `p ∈ fDivBallPos` to `q ∈ fDivBall` stays in
`fDivBallPos` (covering `γ_t = 1 / (t + 2)` in Algorithm 5). -/
theorem frankWolfeStep_mem_fDivBallPos {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici (0 : ℝ)) f)
    {L : ℕ} {τ : ℝ} {p q : Fin L → ℝ} (hp : p ∈ fDivBallPos f L τ) (hq : q ∈ fDivBall f L τ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    frankWolfeStep γ p q ∈ fDivBallPos f L τ := by
  rw [mem_fDivBallPos_iff] at hp ⊢
  refine ⟨frankWolfeStep_mem_fDivBall hf hp.1 hq hγ0 hγ1.le, fun ℓ => ?_⟩
  rw [frankWolfeStep_apply]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hγ0 ((mem_fDivBall_iff.mp hq).1 ℓ))
    (mul_pos (sub_pos.mpr hγ1) (hp.2 ℓ))

private lemma sq_div_convex_comb {y₁ y₂ u₁ u₂ a b : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * y₁ + b * y₂) ^ 2 / (a * u₁ + b * u₂) ≤ a * (y₁ ^ 2 / u₁) + b * (y₂ ^ 2 / u₂) := by
  have hu_pos : 0 < a * u₁ + b * u₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hu₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu₁) (mul_nonneg hb hu₂.le)
  rw [← sub_nonneg, show a * (y₁ ^ 2 / u₁) + b * (y₂ ^ 2 / u₂) -
      (a * y₁ + b * y₂) ^ 2 / (a * u₁ + b * u₂) =
      a * b * (y₁ * u₂ - y₂ * u₁) ^ 2 / (u₁ * u₂ * (a * u₁ + b * u₂)) by
    field_simp [hu₁.ne', hu₂.ne', hu_pos.ne']; ring]
  positivity

private lemma convexOn_quadOverShift {L : ℕ} (n : ℕ) (V : Fin L → ℕ) (c : ℝ)
    {S : Set (Fin L → ℝ)} (hS : Convex ℝ S) (hpos : ∀ p ∈ S, ∀ ℓ, 0 < p ℓ + c) :
    ConvexOn ℝ S (fun p => (n : ℝ)⁻¹ * ∑ ℓ, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / (p ℓ + c)) := by
  refine ⟨hS, fun p hp q hq a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hsum : ∑ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) * (a * p ℓ + b * q ℓ)) ^ 2 /
        (a * p ℓ + b * q ℓ + c) ≤
      a * ∑ ℓ, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / (p ℓ + c) +
        b * ∑ ℓ, ((V ℓ : ℝ) - (n : ℝ) * q ℓ) ^ 2 / (q ℓ + c) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hnum : (V ℓ : ℝ) - (n : ℝ) * (a * p ℓ + b * q ℓ) =
        a * ((V ℓ : ℝ) - (n : ℝ) * p ℓ) + b * ((V ℓ : ℝ) - (n : ℝ) * q ℓ) := by
      calc (V ℓ : ℝ) - (n : ℝ) * (a * p ℓ + b * q ℓ)
          = (a + b) * (V ℓ : ℝ) - (n : ℝ) * (a * p ℓ + b * q ℓ) := by rw [hab, one_mul]
        _ = _ := by ring
    have hden : a * p ℓ + b * q ℓ + c = a * (p ℓ + c) + b * (q ℓ + c) := by
      calc a * p ℓ + b * q ℓ + c = a * p ℓ + b * q ℓ + (a + b) * c := by rw [hab, one_mul]
        _ = _ := by ring
    rw [hnum, hden]
    exact sq_div_convex_comb (hpos p hp ℓ) (hpos q hq ℓ) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
  linarith [show (n : ℝ)⁻¹ * (a * ∑ ℓ, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / (p ℓ + c) +
      b * ∑ ℓ, ((V ℓ : ℝ) - (n : ℝ) * q ℓ) ^ 2 / (q ℓ + c)) =
    a * ((n : ℝ)⁻¹ * ∑ ℓ, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / (p ℓ + c)) +
      b * ((n : ℝ)⁻¹ * ∑ ℓ, ((V ℓ : ℝ) - (n : ℝ) * q ℓ) ^ 2 / (q ℓ + c)) by ring]

/-- The finite-sample GRASP objective `objFinite n V` is convex on `{p | ∀ ℓ, 0 ≤ p ℓ}`. -/
theorem convexOn_objFinite {L : ℕ} (n : ℕ) (V : Fin L → ℕ) :
    ConvexOn ℝ {p : Fin L → ℝ | ∀ ℓ, 0 ≤ p ℓ} (objFinite n V) := by
  have hS : Convex ℝ {p : Fin L → ℝ | ∀ ℓ, 0 ≤ p ℓ} := fun p hp q hq a b ha hb _ ℓ =>
    add_nonneg (mul_nonneg ha (hp ℓ)) (mul_nonneg hb (hq ℓ))
  rw [show objFinite n V = fun p => (n : ℝ)⁻¹ *
      ∑ ℓ, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / (p ℓ + (L : ℝ)⁻¹) by ext p; exact objFinite_def n V p]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨hS, fun _ _ _ _ _ _ _ _ _ => by simp⟩
  · exact convexOn_quadOverShift n V (L : ℝ)⁻¹ hS fun p hp ℓ =>
      add_pos_of_nonneg_of_pos (hp ℓ) (inv_pos.mpr (Nat.cast_pos.mpr hL))

/-- The asymptotic GRASP objective `objAsym n V` is convex on `{p | ∀ ℓ, 0 < p ℓ}`. -/
theorem convexOn_objAsym {L : ℕ} (n : ℕ) (V : Fin L → ℕ) :
    ConvexOn ℝ {p : Fin L → ℝ | ∀ ℓ, 0 < p ℓ} (objAsym n V) := by
  have hS : Convex ℝ {p : Fin L → ℝ | ∀ ℓ, 0 < p ℓ} := fun p hp q hq a b ha hb hab ℓ => by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hq ℓ
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hp ℓ)) (mul_nonneg hb (hq ℓ).le)
  rw [show objAsym n V = fun p =>
      (n : ℝ)⁻¹ * ∑ ℓ, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / (p ℓ + 0) by ext p; simp [objAsym_def]]
  exact convexOn_quadOverShift n V 0 hS fun p hp ℓ => by simpa using hp ℓ

/-! ### Section 2: Proposition 10 — Duality, Corrected Optimality, and Counterexamples -/

private lemma realFenchelConj_ne_bot (f : ℝ → ℝ) (y : ℝ) : realFenchelConj f y ≠ ⊥ := by
  rw [realFenchelConj_def]
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-f 0)) (le_iSup_of_le (0 : ℝ) (by simp))

private lemma finset_sum_ereal_eq_top_of_mem {ι : Type*} (s : Finset ι) (g : ι → EReal)
    (hg : ∀ i ∈ s, g i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : g i₀ = ⊤) :
    ∑ i ∈ s, g i = ⊤ := by
  classical
  have hnb : ∀ t ⊆ s, ∑ i ∈ t, g i ≠ ⊥ := fun t ht => by
    induction t using Finset.induction with
    | empty => simp
    | @insert a u ha ih =>
        rw [Finset.sum_insert ha]
        exact EReal.add_ne_bot_iff.mpr ⟨hg a (ht (Finset.mem_insert_self a u)),
          ih fun i hi => ht (Finset.mem_insert_of_mem hi)⟩
  rw [← Finset.add_sum_erase s g hi₀, htop]
  exact EReal.top_add_of_ne_bot (hnb _ (Finset.erase_subset _ _))

private lemma dual_linear_sum_identity {L : ℕ} (hL : 0 < L) {q x : Fin L → ℝ}
    (hq1 : ∑ ℓ, q ℓ = 1) {lam : ℝ} (hlam : lam ≠ 0) (eta : ℝ) :
    (lam / (L : ℝ)) * ∑ ℓ : Fin L, (((-eta - x ℓ) / lam) * ((L : ℝ) * q ℓ)) =
      -eta - ∑ ℓ : Fin L, q ℓ * x ℓ := by
  have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  calc (lam / (L : ℝ)) * ∑ ℓ : Fin L, (((-eta - x ℓ) / lam) * ((L : ℝ) * q ℓ))
      = ∑ ℓ : Fin L, (-eta * q ℓ - q ℓ * x ℓ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ => by field_simp [hlam, hL_ne]
    _ = -eta - ∑ ℓ : Fin L, q ℓ * x ℓ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq1, mul_one]

/-- Weak duality for Proposition 10: for `L > 0`, `q ∈ fDivBall f L τ`, `lam > 0`, and `eta : ℝ`,
`-linearMinDualObj f x τ lam eta ≤ ∑ ℓ, q ℓ * x ℓ`. -/
theorem propo_linear_f_weak_duality {f : ℝ → ℝ} {L : ℕ} (hL : 0 < L) {x : Fin L → ℝ} {τ : ℝ}
    {q : Fin L → ℝ} (hq : q ∈ fDivBall f L τ) {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) :
    -(linearMinDualObj f x τ lam eta) ≤ ((∑ ℓ, q ℓ * x ℓ : ℝ) : EReal) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [mem_fDivBall_iff] at hq
  rw [linearMinDualObj_def]
  by_cases htop : ∃ ℓ₀ : Fin L, realFenchelConj f ((-eta - x ℓ₀) / lam) = ⊤
  · obtain ⟨ℓ₀, hℓ₀⟩ := htop
    rw [finset_sum_ereal_eq_top_of_mem Finset.univ
        (fun ℓ => realFenchelConj f ((-eta - x ℓ) / lam))
        (fun ℓ _ => realFenchelConj_ne_bot f _) (Finset.mem_univ ℓ₀) hℓ₀,
      EReal.mul_top_of_pos (EReal.coe_pos.mpr (div_pos hlam hL_pos)),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact bot_le
  · push Not at htop
    have hfin : ∀ ℓ : Fin L, realFenchelConj f ((-eta - x ℓ) / lam) =
        ((realFenchelConjReal f ((-eta - x ℓ) / lam) : ℝ) : EReal) := fun ℓ => by
      rw [realFenchelConjReal_def]
      exact (EReal.coe_toReal (htop ℓ) (realFenchelConj_ne_bot f _)).symm
    have hsum_fy := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun ℓ _ =>
        mul_sub_realFenchelConjReal_le f ((L : ℝ) * q ℓ) ((-eta - x ℓ) / lam) (htop ℓ))
      (div_pos hlam hL_pos).le
    rw [Finset.sum_sub_distrib, mul_sub, dual_linear_sum_identity hL hq.2.1 hlam.ne' eta]
      at hsum_fy
    have hRHS : (lam / (L : ℝ)) * ∑ ℓ : Fin L, f ((L : ℝ) * q ℓ) ≤ lam * τ := by
      rw [div_eq_mul_inv, mul_assoc]; exact mul_le_mul_of_nonneg_left hq.2.2 hlam.le
    simp_rw [hfin]
    rw [← EReal.coe_finsetSum, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_neg,
      EReal.coe_le_coe_iff]
    linarith [hRHS, hsum_fy]

/-- Corrected Proposition 10 (sufficient optimality condition): if `qStar ∈ fDivBall f L τ`,
`0 < lamStar`, `(-x ℓ - etaStar) / lamStar ∈ realSubdiff f ((L : ℝ) * qStar ℓ)` for all `ℓ`, and
complementary slackness holds, then `qStar` minimizes `q ↦ ∑ ℓ, q ℓ * x ℓ` over `fDivBall f L τ`,
`(lamStar, etaStar)` minimizes `linearMinDualObj f x τ` over `{lam > 0} × ℝ`, and strong duality
holds with zero gap. -/
theorem propo_linear_f_corrected_sufficient {f : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {x : Fin L → ℝ} {τ : ℝ} {qStar : Fin L → ℝ} (hq : qStar ∈ fDivBall f L τ)
    {lamStar : ℝ} (hlam : 0 < lamStar) (etaStar : ℝ)
    (hSub : ∀ ℓ : Fin L, (-x ℓ - etaStar) / lamStar ∈ realSubdiff f ((L : ℝ) * qStar ℓ))
    (hComp : lamStar * ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * qStar ℓ) - τ) = 0) :
    IsMinOn (fun q => ∑ ℓ : Fin L, q ℓ * x ℓ) (fDivBall f L τ) qStar ∧
      -(linearMinDualObj f x τ lamStar etaStar) = ((∑ ℓ, qStar ℓ * x ℓ : ℝ) : EReal) ∧
      ∀ lam > 0, ∀ eta : ℝ,
        linearMinDualObj f x τ lamStar etaStar ≤ linearMinDualObj f x τ lam eta := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [mem_fDivBall_iff] at hq
  have htau : (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * qStar ℓ) = τ := by
    linarith [(mul_eq_zero.mp hComp).resolve_left hlam.ne']
  have hsub' : ∀ ℓ : Fin L, (-etaStar - x ℓ) / lamStar ∈ realSubdiff f ((L : ℝ) * qStar ℓ) :=
    fun ℓ => by simpa [sub_eq_add_neg, add_comm] using hSub ℓ
  have hgap : -(linearMinDualObj f x τ lamStar etaStar) = ((∑ ℓ, qStar ℓ * x ℓ : ℝ) : EReal) := by
    have hcoe : ∀ ℓ : Fin L, realFenchelConj f ((-etaStar - x ℓ) / lamStar) =
        ((realFenchelConjReal f ((-etaStar - x ℓ) / lamStar) : ℝ) : EReal) := fun ℓ => by
      rw [realFenchelConjReal_def]
      exact (EReal.coe_toReal (realFenchelConj_ne_top_of_mem_realSubdiff (hsub' ℓ))
        (realFenchelConj_ne_bot f _)).symm
    have hsum : ∑ ℓ : Fin L, realFenchelConjReal f ((-etaStar - x ℓ) / lamStar) =
        ∑ ℓ : Fin L, (((-etaStar - x ℓ) / lamStar) * ((L : ℝ) * qStar ℓ) -
          f ((L : ℝ) * qStar ℓ)) :=
      Finset.sum_congr rfl fun ℓ _ => by
        linarith [mul_sub_realFenchelConjReal_eq_of_mem_realSubdiff (hsub' ℓ)]
    have hft : (lamStar / (L : ℝ)) * ∑ ℓ : Fin L, f ((L : ℝ) * qStar ℓ) = lamStar * τ := by
      rw [← htau]; field_simp [hL_pos.ne']
    rw [linearMinDualObj_def]
    simp_rw [hcoe]
    rw [← EReal.coe_finsetSum, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_neg,
      EReal.coe_eq_coe_iff, hsum, Finset.sum_sub_distrib, mul_sub,
      dual_linear_sum_identity hL hq.2.1 hlam.ne' etaStar, hft]
    ring
  refine ⟨fun q hq_mem => ?_, hgap, fun lam hlam_pos eta => ?_⟩
  · have hweak := propo_linear_f_weak_duality hL (x := x) hq_mem hlam etaStar
    rw [hgap] at hweak; exact EReal.coe_le_coe_iff.mp hweak
  · have hweak := propo_linear_f_weak_duality hL (x := x) (mem_fDivBall_iff.mpr hq) hlam_pos eta
    rw [← hgap] at hweak; exact EReal.neg_le_neg_iff.mp hweak

/-- Slater saddle-point existence for Proposition 10: under Slater's condition `f 1 < τ` with `f`
convex on `[0, ∞)`, any primal minimizer `qStar ∈ fDivBall f L τ` admits a multiplier
`lamStar ≥ 0` satisfying complementary slackness and the simplex Lagrangian inequality. -/
theorem propo_linear_f_saddle_of_slater {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici (0 : ℝ)) f)
    {L : ℕ} (hL : 0 < L) {x : Fin L → ℝ} {τ : ℝ} (hSlater : f 1 < τ)
    {qStar : Fin L → ℝ} (hq : qStar ∈ fDivBall f L τ)
    (hmin : IsMinOn (fun q => ∑ ℓ : Fin L, q ℓ * x ℓ) (fDivBall f L τ) qStar) :
    ∃ lamStar : ℝ, 0 ≤ lamStar ∧
      lamStar * ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * qStar ℓ) - τ) = 0 ∧
      ∀ q : Fin L → ℝ, (∀ ℓ, 0 ≤ q ℓ) → ∑ ℓ, q ℓ = 1 →
        ∑ ℓ, qStar ℓ * x ℓ ≤
          ∑ ℓ, q ℓ * x ℓ + lamStar * ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * q ℓ) - τ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let C : Set (Fin L → ℝ) := {q | (∀ ℓ, 0 ≤ q ℓ) ∧ ∑ ℓ, q ℓ = 1}
  let f₀ : (Fin L → ℝ) → ℝ := fun q => ∑ ℓ, q ℓ * x ℓ
  let g : Unit → (Fin L → ℝ) → ℝ := fun _ q => (L : ℝ)⁻¹ * ∑ ℓ, f ((L : ℝ) * q ℓ) - τ
  have hC : Convex ℝ C := fun p hp q hq a b ha hb hab =>
    ⟨fun ℓ => add_nonneg (mul_nonneg ha (hp.1 ℓ)) (mul_nonneg hb (hq.1 ℓ)), by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hp.2, hq.2, hab]⟩
  have hf₀ : ConvexOn ℝ C f₀ := ⟨hC, fun p _ q _ a b _ _ _ => by
    simp only [f₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]; exact le_rfl⟩
  have hg : ∀ i : Unit, ConvexOn ℝ C (g i) := fun _ => ⟨hC, fun p hp q hq a b ha hb hab => by
    simp only [g, smul_eq_mul]
    linarith [convexOn_avg_fDiv hf hp.1 hq.1 ha hb hab,
      show τ = a * τ + b * τ by rw [← add_mul, hab, one_mul]]⟩
  have hsl : TauCeti.HasSlaterCondition C g := (TauCeti.hasSlaterCondition_iff).mpr
    ⟨fun _ => (L : ℝ)⁻¹, ⟨fun _ => inv_nonneg.mpr hL_pos.le, by simp [hL_pos.ne']⟩,
      fun _ => by simp [g, mul_inv_cancel₀ hL_pos.ne', inv_mul_cancel_left₀ hL_pos.ne']; linarith⟩
  have hfeas : TauCeti.ineqFeasibleSet C g = fDivBall f L τ := by
    ext q; simp only [TauCeti.mem_ineqFeasibleSet_iff, mem_fDivBall_iff, C, g, mem_ofPred_eq]
    exact ⟨fun ⟨h12, h3⟩ => ⟨h12.1, h12.2, sub_nonpos.mp (h3 ())⟩,
      fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun _ => sub_nonpos.mpr h3⟩⟩
  obtain ⟨lamBar, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
    hC hf₀ hg hsl (by rwa [hfeas]) (by rwa [hfeas])
  obtain ⟨_, hlam_nn, hcomp, hminL⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.mp hsad
  refine ⟨lamBar (), hlam_nn (), hcomp (), fun q hq0 hq1 => ?_⟩
  have hle := hminL q ⟨hq0, hq1⟩
  simp only [TauCeti.ineqLagrangian_def, Fintype.sum_unique, f₀, g] at hle
  linarith [hcomp ()]

private lemma exists_common_subdiff_on_simplex {L : ℕ} (hL : 0 < L)
    {qStar : Fin L → ℝ} (hq_pos : ∀ ℓ, 0 < qStar ℓ) (hq1 : ∑ ℓ, qStar ℓ = 1)
    {φ : Fin L → ℝ → ℝ} (hφ : ∀ ℓ, ConvexOn ℝ univ (φ ℓ))
    (hmin : ∀ q : Fin L → ℝ, (∀ ℓ, 0 ≤ q ℓ) → ∑ ℓ, q ℓ = 1 →
      ∑ ℓ, φ ℓ (qStar ℓ) ≤ ∑ ℓ, φ ℓ (q ℓ)) :
    ∃ c : ℝ, ∀ ℓ : Fin L, c ∈ realSubdiff (φ ℓ) (qStar ℓ) := by
  classical
  have hsec : ∀ i j : Fin L, ∀ ε₁ > 0, ∀ ε₂ > 0,
      (φ j (qStar j) - φ j (qStar j - ε₂)) / ε₂ ≤
        (φ i (qStar i + ε₁) - φ i (qStar i)) / ε₁ := by
    intro i j ε₁ hε₁ ε₂ hε₂
    by_cases hij : i = j
    · subst hij
      simpa [sub_sub_cancel, add_sub_cancel_left] using (hφ i).slope_mono_adjacent
        (mem_univ _) (mem_univ _) (sub_lt_self (qStar i) hε₂) (lt_add_of_pos_right (qStar i) hε₁)
    · let ε : ℝ := min (min ε₁ ε₂) (qStar j / 2)
      have hε_pos : 0 < ε := lt_min (lt_min hε₁ hε₂) (half_pos (hq_pos j))
      have hε₁' : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hε₂' : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
      have hε_j : ε ≤ qStar j / 2 := min_le_right _ _
      let q : Fin L → ℝ :=
        fun ℓ => if ℓ = i then qStar i + ε else if ℓ = j then qStar j - ε else qStar ℓ
      have hq0 : ∀ ℓ, 0 ≤ q ℓ := fun ℓ => by
        dsimp only [q]; split_ifs <;> linarith [hq_pos i, hq_pos j, hq_pos ℓ, hε_pos, hε_j]
      have hqsum : ∑ ℓ, q ℓ = 1 := by
        have h0 : ∑ ℓ, (q ℓ - qStar ℓ) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
          have hrest : ∑ ℓ ∈ (Finset.univ.erase i).erase j, (q ℓ - qStar ℓ) = 0 :=
            Finset.sum_eq_zero fun ℓ hℓ => by
              have hℓj := Finset.ne_of_mem_erase hℓ
              have hℓi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hℓ)
              simp [q, hℓi, hℓj]
          simp [q, Ne.symm hij, hrest]
        rw [Finset.sum_sub_distrib] at h0; linarith
      have hdiff : ∑ ℓ, (φ ℓ (q ℓ) - φ ℓ (qStar ℓ)) =
          (φ i (qStar i + ε) - φ i (qStar i)) - (φ j (qStar j) - φ j (qStar j - ε)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hrest : ∑ ℓ ∈ (Finset.univ.erase i).erase j, (φ ℓ (q ℓ) - φ ℓ (qStar ℓ)) = 0 :=
          Finset.sum_eq_zero fun ℓ hℓ => by
            have hℓj := Finset.ne_of_mem_erase hℓ
            have hℓi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hℓ)
            simp [q, hℓi, hℓj]
        simp [q, Ne.symm hij, hrest]; ring
      rw [Finset.sum_sub_distrib] at hdiff
      have hmid : (φ j (qStar j) - φ j (qStar j - ε)) / ε ≤
          (φ i (qStar i + ε) - φ i (qStar i)) / ε :=
        div_le_div_of_nonneg_right (by linarith [hmin q hq0 hqsum]) hε_pos.le
      have hleft : (φ j (qStar j) - φ j (qStar j - ε₂)) / ε₂ ≤
          (φ j (qStar j) - φ j (qStar j - ε)) / ε := by
        rcases eq_or_lt_of_le hε₂' with h_eq | _
        · rw [h_eq]
        · simpa [sub_sub_cancel] using (hφ j).secant_mono_aux3 (mem_univ _) (mem_univ _)
            (show qStar j - ε₂ < qStar j - ε by linarith) (sub_lt_self (qStar j) hε_pos)
      have hright : (φ i (qStar i + ε) - φ i (qStar i)) / ε ≤
          (φ i (qStar i + ε₁) - φ i (qStar i)) / ε₁ := by
        rcases eq_or_lt_of_le hε₁' with h_eq | _
        · rw [h_eq]
        · simpa [add_sub_cancel_left] using (hφ i).secant_mono_aux2 (mem_univ _) (mem_univ _)
            (lt_add_of_pos_right (qStar i) hε_pos) (show qStar i + ε < qStar i + ε₁ by linarith)
      exact hleft.trans (hmid.trans hright)
  let S : Set ℝ := {r | ∃ j : Fin L, ∃ ε > 0, r = (φ j (qStar j) - φ j (qStar j - ε)) / ε}
  let i₀ : Fin L := ⟨0, hL⟩
  have hS_ne : S.Nonempty := ⟨_, i₀, 1, one_pos, rfl⟩
  have hS_bdd : BddAbove S := ⟨(φ i₀ (qStar i₀ + 1) - φ i₀ (qStar i₀)) / 1,
    by rintro _ ⟨j, ε, hε, rfl⟩; exact hsec i₀ j 1 one_pos ε hε⟩
  refine ⟨sSup S, fun ℓ => mem_realSubdiff_iff.mpr fun s => ?_⟩
  rcases lt_trichotomy s (qStar ℓ) with hlt | rfl | hgt
  · have hε : 0 < qStar ℓ - s := sub_pos.mpr hlt
    have hmul := mul_le_mul_of_nonneg_right (le_csSup hS_bdd ⟨ℓ, qStar ℓ - s, hε, rfl⟩) hε.le
    rw [sub_sub_cancel, div_mul_cancel₀ _ hε.ne'] at hmul; linarith
  · simp
  · have hε : 0 < s - qStar ℓ := sub_pos.mpr hgt
    have hle : sSup S ≤ (φ ℓ s - φ ℓ (qStar ℓ)) / (s - qStar ℓ) := csSup_le hS_ne <| by
      rintro _ ⟨j, ε₂, hε₂, rfl⟩
      simpa [add_sub_cancel] using hsec ℓ j (s - qStar ℓ) hε ε₂ hε₂
    have hmul := mul_le_mul_of_nonneg_right hle hε.le
    rw [div_mul_cancel₀ _ hε.ne'] at hmul; linarith

/-- Strong duality and KKT subgradient characterization for Proposition 10 under Slater's condition
`f 1 < τ` at any strictly positive minimizer `qStar` (`∀ ℓ, 0 < qStar ℓ`). -/
theorem propo_linear_f_strong_duality {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {L : ℕ} (hL : 0 < L) {x : Fin L → ℝ} {τ : ℝ} (hSlater : f 1 < τ)
    {qStar : Fin L → ℝ} (hq : qStar ∈ fDivBall f L τ)
    (hq_pos : ∀ ℓ, 0 < qStar ℓ)
    (hmin : IsMinOn (fun q => ∑ ℓ : Fin L, q ℓ * x ℓ) (fDivBall f L τ) qStar) :
    ∃ (lamStar etaStar : ℝ), 0 ≤ lamStar ∧
      lamStar * ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * qStar ℓ) - τ) = 0 ∧
      (∀ ℓ : Fin L, (-x ℓ - etaStar) ∈ realSubdiff (fun s => lamStar * f s) ((L : ℝ) * qStar ℓ)) ∧
      (0 < lamStar →
        (∀ ℓ : Fin L, (-x ℓ - etaStar) / lamStar ∈ realSubdiff f ((L : ℝ) * qStar ℓ)) ∧
        -(linearMinDualObj f x τ lamStar etaStar) = ((∑ ℓ, qStar ℓ * x ℓ : ℝ) : EReal) ∧
        ∀ lam > 0, ∀ eta : ℝ,
          linearMinDualObj f x τ lamStar etaStar ≤ linearMinDualObj f x τ lam eta) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  obtain ⟨lamStar, hlam_nn, hcomp, hLmin⟩ := propo_linear_f_saddle_of_slater
    (hf.subset (subset_univ _) (convex_Ici 0)) hL hSlater hq hmin
  let φ : Fin L → ℝ → ℝ := fun ℓ t => x ℓ * t + (lamStar / (L : ℝ)) * f ((L : ℝ) * t)
  have hφ : ∀ ℓ : Fin L, ConvexOn ℝ univ (φ ℓ) := fun ℓ =>
    ⟨convex_univ, fun u _ v _ a b ha hb hab => by
      simp only [φ, smul_eq_mul]
      have hf_conv := hf.2 (mem_univ ((L : ℝ) * u)) (mem_univ ((L : ℝ) * v)) ha hb hab
      simp only [smul_eq_mul] at hf_conv
      rw [show (L : ℝ) * (a * u + b * v) = a * ((L : ℝ) * u) + b * ((L : ℝ) * v) by ring]
      nlinarith [mul_le_mul_of_nonneg_left hf_conv (div_nonneg hlam_nn hL_pos.le),
        show x ℓ * (a * u + b * v) = a * (x ℓ * u) + b * (x ℓ * v) by ring]⟩
  have hφ_min : ∀ q : Fin L → ℝ, (∀ ℓ, 0 ≤ q ℓ) → ∑ ℓ, q ℓ = 1 →
      ∑ ℓ, φ ℓ (qStar ℓ) ≤ ∑ ℓ, φ ℓ (q ℓ) := fun q hq0 hq1 => by
    have hsum_eq : ∀ p : Fin L → ℝ, ∑ ℓ : Fin L, φ ℓ (p ℓ) =
        ∑ ℓ : Fin L, p ℓ * x ℓ + lamStar * ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * p ℓ)) :=
      fun p => by
        simp only [φ, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl fun ℓ _ => mul_comm (x ℓ) (p ℓ), div_eq_mul_inv, mul_assoc]
    rw [hsum_eq qStar, hsum_eq q]; linarith [hLmin q hq0 hq1]
  obtain ⟨c, hc⟩ :=
    exists_common_subdiff_on_simplex hL hq_pos (mem_fDivBall_iff.mp hq).2.1 hφ hφ_min
  have hSub0 :
      ∀ ℓ : Fin L, (-x ℓ - -c) ∈ realSubdiff (fun s => lamStar * f s) ((L : ℝ) * qStar ℓ) :=
    fun ℓ => mem_realSubdiff_iff.mpr fun s => by
      have hs := mul_le_mul_of_nonneg_left ((mem_realSubdiff_iff.mp (hc ℓ)) (s / (L : ℝ))) hL_pos.le
      simp only [φ, mul_div_cancel₀ _ hL_pos.ne'] at hs
      have hid : (L : ℝ) * (x ℓ * (s / (L : ℝ)) + lamStar / (L : ℝ) * f s -
          (x ℓ * qStar ℓ + lamStar / (L : ℝ) * f ((L : ℝ) * qStar ℓ))) =
          x ℓ * (s - (L : ℝ) * qStar ℓ) + (lamStar * f s - lamStar * f ((L : ℝ) * qStar ℓ)) := by
        field_simp [hL_pos.ne']; ring
      rw [show (L : ℝ) * (c * (s / (L : ℝ) - qStar ℓ)) = c * (s - (L : ℝ) * qStar ℓ) by
        field_simp [hL_pos.ne'], hid] at hs
      linarith
  refine ⟨lamStar, -c, hlam_nn, hcomp, hSub0, fun hlam_pos => ?_⟩
  have hSub : ∀ ℓ : Fin L, (-x ℓ - -c) / lamStar ∈ realSubdiff f ((L : ℝ) * qStar ℓ) :=
    fun ℓ => mem_realSubdiff_iff.mpr fun s => by
      have hs := div_le_div_of_nonneg_right (mem_realSubdiff_iff.mp (hSub0 ℓ) s) hlam_pos.le
      rw [show (lamStar * f s - lamStar * f ((L : ℝ) * qStar ℓ)) / lamStar =
        f s - f ((L : ℝ) * qStar ℓ) by field_simp [hlam_pos.ne']] at hs
      linarith [show (-x ℓ - -c) * (s - (L : ℝ) * qStar ℓ) / lamStar =
        ((-x ℓ - -c) / lamStar) * (s - (L : ℝ) * qStar ℓ) by ring]
  have hsuff := propo_linear_f_corrected_sufficient hL hq hlam_pos (-c) hSub hcomp
  exact ⟨hSub, hsuff.2.1, hsuff.2.2⟩

/-- When `qStar` is strictly positive and `x` is non-constant, `lamStar > 0` holds
automatically in `propo_linear_f_strong_duality`, giving zero duality gap and subgradient
optimality `(-x ℓ - etaStar) / lamStar ∈ realSubdiff f ((L : ℝ) * qStar ℓ)`. -/
theorem propo_linear_f_strong_duality_pos_lam {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {L : ℕ} (hL : 0 < L) {x : Fin L → ℝ} (hx_nonconst : ∃ i j : Fin L, x i ≠ x j)
    {τ : ℝ} (hSlater : f 1 < τ) {qStar : Fin L → ℝ} (hq : qStar ∈ fDivBall f L τ)
    (hq_pos : ∀ ℓ, 0 < qStar ℓ)
    (hmin : IsMinOn (fun q => ∑ ℓ : Fin L, q ℓ * x ℓ) (fDivBall f L τ) qStar) :
    ∃ (lamStar etaStar : ℝ), 0 < lamStar ∧
      lamStar * ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * qStar ℓ) - τ) = 0 ∧
      (∀ ℓ : Fin L, (-x ℓ - etaStar) / lamStar ∈ realSubdiff f ((L : ℝ) * qStar ℓ)) ∧
      -(linearMinDualObj f x τ lamStar etaStar) = ((∑ ℓ, qStar ℓ * x ℓ : ℝ) : EReal) ∧
      ∀ lam > 0, ∀ eta : ℝ,
        linearMinDualObj f x τ lamStar etaStar ≤ linearMinDualObj f x τ lam eta := by
  obtain ⟨lamStar, etaStar, hlam_nn, hcomp, hSub0, hpos⟩ :=
    propo_linear_f_strong_duality hf hL hSlater hq hq_pos hmin
  have hlam_pos : 0 < lamStar := by
    rcases eq_or_lt_of_le hlam_nn with h0 | hlt
    · exfalso; obtain ⟨i, j, hij⟩ := hx_nonconst
      have hi1 := (mem_realSubdiff_iff.mp (hSub0 i)) ((L : ℝ) * qStar i + 1)
      have hi2 := (mem_realSubdiff_iff.mp (hSub0 i)) ((L : ℝ) * qStar i - 1)
      have hj1 := (mem_realSubdiff_iff.mp (hSub0 j)) ((L : ℝ) * qStar j + 1)
      have hj2 := (mem_realSubdiff_iff.mp (hSub0 j)) ((L : ℝ) * qStar j - 1)
      simp only [← h0, zero_mul, sub_self, add_sub_cancel_left, sub_sub_cancel_left, mul_one,
        mul_neg] at hi1 hi2 hj1 hj2
      exact hij (by linarith)
    · exact hlt
  obtain ⟨hSub, hgap, hdual⟩ := hpos hlam_pos
  exact ⟨lamStar, etaStar, hlam_pos, hcomp, hSub, hgap, hdual⟩

private lemma realFenchelConj_sq_sub_one (y : ℝ) :
    realFenchelConj (fun t => (t - 1) ^ 2) y = ((y ^ 2 / 4 + y : ℝ) : EReal) := by
  rw [realFenchelConj_def]
  refine le_antisymm (iSup_le fun s => by
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg (s - (1 + y / 2))])
    (le_iSup_of_le (1 + y / 2) (by
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [show (1 + y / 2) * y - (1 + y / 2 - 1) ^ 2 = y ^ 2 / 4 + y by ring]))

private lemma strictConvexOn_sq_sub_one : StrictConvexOn ℝ univ (fun t : ℝ => (t - 1) ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hpos : 0 < a * b * (u - v) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
  have hid : a * (u - 1) ^ 2 + b * (v - 1) ^ 2 - (a * u + b * v - 1) ^ 2 =
      a * b * (u - v) ^ 2 := by
    calc a * (u - 1) ^ 2 + b * (v - 1) ^ 2 - (a * u + b * v - 1) ^ 2
        = (a + b) * (a * (u - 1) ^ 2 + b * (v - 1) ^ 2) -
            (a * (u - 1) + b * (v - 1)) ^ 2 := by
          rw [hab, one_mul, show a * u + b * v - 1 = a * (u - 1) + b * (v - 1) by
            calc a * u + b * v - 1 = a * u + b * v - (a + b) := by rw [hab]
              _ = _ := by ring]
      _ = _ := by ring
  linarith

/-- **Erratum (Proposition 10, line 1435; Alg. 4, line 1457; Alg. 5, line 1480; Appendix B,
line 2438):** The literal condition `(-x ℓ - η*) / (L λ*) ∈ ∂f(q*_ℓ)` has a spurious `1/L` factor
and omits the `L` scaling inside `∂f(L q*_ℓ)`. On `L = 2`, `f(t) = (t - 1)^2`, `τ = 1/4`,
`x = ![0, 2]`, `(1, -1)` is the unique dual minimizer on `{λ > 0} × ℝ`, yet the literal condition
forces `qPaper = ![5/4, 3/4] ∉ fDivBall f 2 τ`, whereas `(-x ℓ - η*) / λ* ∈ ∂f(L q*_ℓ)` yields
`qTrue = ![3/4, 1/4]`. -/
theorem erratum_propo_linear_f_counterexample :
    let f : ℝ → ℝ := fun t => (t - 1) ^ 2
    let τ : ℝ := 1 / 4
    let x : Fin 2 → ℝ := ![0, 2]
    let qTrue : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    ConvexOn ℝ univ f ∧ StrictConvexOn ℝ univ f ∧ Continuous f ∧ f 1 = 0 ∧ f 1 < τ ∧
      (∀ lam > 0, ∀ eta : ℝ, linearMinDualObj f x τ 1 (-1) ≤ linearMinDualObj f x τ lam eta) ∧
      (∀ lam > 0, ∀ eta : ℝ,
        linearMinDualObj f x τ lam eta = linearMinDualObj f x τ 1 (-1) → lam = 1 ∧ eta = -1) ∧
      (∀ qPaper : Fin 2 → ℝ,
        (∀ ℓ : Fin 2, (-x ℓ - (-1 : ℝ)) / ((2 : ℝ) * (1 : ℝ)) ∈ realSubdiff f (qPaper ℓ)) →
          qPaper = ![5 / 4, 3 / 4] ∧ qPaper ∉ fDivBall f 2 τ) ∧
      (qTrue ∈ fDivBall f 2 τ ∧
        (∀ ℓ : Fin 2, (-x ℓ - (-1 : ℝ)) / (1 : ℝ) ∈ realSubdiff f ((2 : ℝ) * qTrue ℓ)) ∧
        IsMinOn (fun q => ∑ ℓ, q ℓ * x ℓ) (fDivBall f 2 τ) qTrue ∧
        -(linearMinDualObj f x τ 1 (-1)) = ((∑ ℓ, qTrue ℓ * x ℓ : ℝ) : EReal)) := by
  intro f τ x qTrue
  have hsconv : StrictConvexOn ℝ univ f := strictConvexOn_sq_sub_one
  have hconv : ConvexOn ℝ univ f := hsconv.convexOn
  have hsub_iff : ∀ u t : ℝ, u ∈ realSubdiff f t ↔ u = 2 * (t - 1) := fun u t => by
    rw [realSubdiff_eq_singleton_of_hasDerivAt hconv (by
      simpa [f] using ((hasDerivAt_id t).fun_sub (hasDerivAt_const t 1)).fun_pow 2),
      mem_singleton_iff]
  have hdual_eval : ∀ lam : ℝ, 0 < lam → ∀ eta : ℝ,
      linearMinDualObj f x τ lam eta =
        ((-1 / 2 + (lam - 1) ^ 2 / (4 * lam) + (eta + 1) ^ 2 / (4 * lam) : ℝ) : EReal) := by
    intro lam hlam eta
    rw [linearMinDualObj_def, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, τ, Nat.cast_ofNat]
    rw [realFenchelConj_sq_sub_one, realFenchelConj_sq_sub_one, ← EReal.coe_add, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]
    field_simp [hlam.ne']; ring
  have hdual_base : linearMinDualObj f x τ 1 (-1) = ((-1 / 2 : ℝ) : EReal) := by
    rw [hdual_eval 1 one_pos (-1)]; norm_num
  have hqTrue_mem : qTrue ∈ fDivBall f 2 τ := mem_fDivBall_iff.mpr
    ⟨fun ℓ => by fin_cases ℓ <;> norm_num [qTrue], by simp [Fin.sum_univ_two, qTrue]; norm_num,
      by simp [Fin.sum_univ_two, qTrue, f, τ]; norm_num⟩
  have hqTrue_sub : ∀ ℓ : Fin 2, (-x ℓ - (-1 : ℝ)) / (1 : ℝ) ∈ realSubdiff f ((2 : ℝ) * qTrue ℓ) :=
    fun ℓ => by rw [hsub_iff]; fin_cases ℓ <;> norm_num [x, qTrue]
  have hsuff := propo_linear_f_corrected_sufficient (by norm_num) hqTrue_mem one_pos (-1)
    hqTrue_sub (by simp [Fin.sum_univ_two, qTrue, f, τ]; norm_num)
  refine ⟨hconv, hsconv, (continuous_id.sub continuous_const).pow 2, by norm_num [f],
    by norm_num [f, τ], ?_, ?_, ?_, ⟨hqTrue_mem, hqTrue_sub, hsuff.1, hsuff.2.1⟩⟩
  · intro lam hlam eta
    rw [hdual_eval lam hlam eta, hdual_base, EReal.coe_le_coe_iff]
    linarith [div_nonneg (sq_nonneg (lam - 1)) (by positivity : (0 : ℝ) ≤ 4 * lam),
      div_nonneg (sq_nonneg (eta + 1)) (by positivity : (0 : ℝ) ≤ 4 * lam)]
  · intro lam hlam eta heq
    rw [hdual_eval lam hlam eta, hdual_base, EReal.coe_eq_coe_iff] at heq
    have h1 : 0 ≤ (lam - 1) ^ 2 / (4 * lam) := div_nonneg (sq_nonneg _) (by positivity)
    have h2 : 0 ≤ (eta + 1) ^ 2 / (4 * lam) := div_nonneg (sq_nonneg _) (by positivity)
    have hz1 := (div_eq_zero_iff.mp (by linarith [h1, h2] :
      (lam - 1) ^ 2 / (4 * lam) = 0)).resolve_right (by positivity)
    have hz2 := (div_eq_zero_iff.mp (by linarith [h1, h2] :
      (eta + 1) ^ 2 / (4 * lam) = 0)).resolve_right (by positivity)
    exact ⟨by linarith [sq_eq_zero_iff.mp hz1], by linarith [sq_eq_zero_iff.mp hz2]⟩
  · intro qPaper hPaper
    have h0 := (hsub_iff _ _).mp (hPaper 0)
    have h1 := (hsub_iff _ _).mp (hPaper 1)
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hq0 : qPaper 0 = 5 / 4 := by linarith
    have hq1 : qPaper 1 = 3 / 4 := by linarith
    refine ⟨by ext ℓ; fin_cases ℓ <;> simp [hq0, hq1], fun hmem => ?_⟩
    rw [mem_fDivBall_iff, Fin.sum_univ_two, hq0, hq1] at hmem; linarith [hmem.2.1]

/-- **Erratum (Appendix B, line 2434):** The dual expression in Appendix B prints
`f*(-(x_ℓ + η) / (L λ))` instead of `f*((-η - x_ℓ) / λ)`. At `L = 2`, `f(t) = (t - 1)^2`,
`τ = 1/4`, `x = ![0, 2]`, `lam = 1`, `eta = -1`, `q = ![3/4, 1/4] ∈ fDivBall f 2 τ`, the negated
Appendix B formula gives `11/16 > 1/2 = qᵀ x`, violating weak duality. -/
theorem erratum_appendixB_dual_counterexample :
    let f : ℝ → ℝ := fun t => (t - 1) ^ 2
    let τ : ℝ := 1 / 4
    let x : Fin 2 → ℝ := ![0, 2]
    let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let appB : EReal :=
      ((1 * τ + (-1 : ℝ) : ℝ) : EReal) +
        ((1 / (2 : ℝ) : ℝ) : EReal) *
          ∑ ℓ : Fin 2, realFenchelConj f (-(x ℓ + (-1 : ℝ)) / ((2 : ℝ) * 1))
    q ∈ fDivBall f 2 τ ∧ ((∑ ℓ, q ℓ * x ℓ : ℝ) : EReal) = ((1 / 2 : ℝ) : EReal) ∧
      -appB = ((11 / 16 : ℝ) : EReal) ∧ ((∑ ℓ, q ℓ * x ℓ : ℝ) : EReal) < -appB := by
  intro f τ x q appB
  have hq : q ∈ fDivBall f 2 τ := mem_fDivBall_iff.mpr
    ⟨fun ℓ => by fin_cases ℓ <;> norm_num [q], by simp [Fin.sum_univ_two, q]; norm_num,
      by simp [Fin.sum_univ_two, q, f, τ]; norm_num⟩
  have hprimal : ((∑ ℓ, q ℓ * x ℓ : ℝ) : EReal) = ((1 / 2 : ℝ) : EReal) := by
    rw [EReal.coe_eq_coe_iff]; simp [Fin.sum_univ_two, q, x]; norm_num
  have happB : -appB = ((11 / 16 : ℝ) : EReal) := by
    simp only [appB, Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one, τ]
    rw [realFenchelConj_sq_sub_one, realFenchelConj_sq_sub_one, ← EReal.coe_add, ← EReal.coe_mul,
      ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    norm_num
  refine ⟨hq, hprimal, happB, ?_⟩
  rw [hprimal, happB, EReal.coe_lt_coe_iff]; norm_num

/-! ### Section 3: Exact Partial Derivatives, Frank–Wolfe Gap, and Section 5 / Example 1 Errata -/

private lemma hasDerivAt_quadOverShift (n V : ℕ) (c : ℝ) (hn : 0 < n) {t : ℝ} (ht : t + c ≠ 0) :
    HasDerivAt (fun s : ℝ => (n : ℝ)⁻¹ * (((V : ℝ) - (n : ℝ) * s) ^ 2 / (s + c)))
      (((n : ℝ) * t - (V : ℝ)) * ((n : ℝ) * t + (V : ℝ) + 2 * (n : ℝ) * c) /
        ((n : ℝ) * (t + c) ^ 2)) t := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hlin : HasDerivAt (fun s : ℝ => (V : ℝ) - (n : ℝ) * s) (-(n : ℝ)) t := by
    simpa using (hasDerivAt_const t (V : ℝ)).fun_sub ((hasDerivAt_id t).const_mul (n : ℝ))
  have hden : HasDerivAt (fun s : ℝ => s + c) 1 t := by
    simpa using (hasDerivAt_id t).fun_add (hasDerivAt_const t c)
  convert ((hlin.fun_pow 2).fun_div hden ht).const_mul (n : ℝ)⁻¹ using 1
  field_simp [hn_ne, ht]; ring

private lemma hasDerivAt_quadOverShift_sum_coord {L n : ℕ} (hn : 0 < n) (V : Fin L → ℕ)
    (c : ℝ) {p : Fin L → ℝ} (ℓ : Fin L) (hpℓ : p ℓ + c ≠ 0) :
    HasDerivAt
      (fun t => (n : ℝ)⁻¹ * ∑ j : Fin L, ((V j : ℝ) - (n : ℝ) * Function.update p ℓ t j) ^ 2 /
        (Function.update p ℓ t j + c))
      (((n : ℝ) * p ℓ - (V ℓ : ℝ)) * ((n : ℝ) * p ℓ + (V ℓ : ℝ) + 2 * (n : ℝ) * c) /
        ((n : ℝ) * (p ℓ + c) ^ 2)) (p ℓ) := by
  let rest : ℝ := (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase ℓ,
    ((V j : ℝ) - (n : ℝ) * p j) ^ 2 / (p j + c)
  have hfun : (fun t => (n : ℝ)⁻¹ * ∑ j : Fin L,
      ((V j : ℝ) - (n : ℝ) * Function.update p ℓ t j) ^ 2 / (Function.update p ℓ t j + c)) =
      fun t => (n : ℝ)⁻¹ * (((V ℓ : ℝ) - (n : ℝ) * t) ^ 2 / (t + c)) + rest := by
    ext t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ), Function.update_self,
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
      mul_add]
  rw [hfun]
  convert (hasDerivAt_quadOverShift n (V ℓ) c hn hpℓ).fun_add (hasDerivAt_const (p ℓ) rest) using 1
  simp only [add_zero]

private lemma hasFDerivAt_quadOverShift_sum {L n : ℕ} (hn : 0 < n) (V : Fin L → ℕ)
    (c : ℝ) {p : Fin L → ℝ} (hp : ∀ ℓ, p ℓ + c ≠ 0) :
    HasFDerivAt (fun q : Fin L → ℝ => (n : ℝ)⁻¹ * ∑ ℓ : Fin L,
        ((V ℓ : ℝ) - (n : ℝ) * q ℓ) ^ 2 / (q ℓ + c))
      (∑ ℓ : Fin L,
        (((n : ℝ) * p ℓ - (V ℓ : ℝ)) * ((n : ℝ) * p ℓ + (V ℓ : ℝ) + 2 * (n : ℝ) * c) /
          ((n : ℝ) * (p ℓ + c) ^ 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ) ℓ) p := by
  rw [show (fun q : Fin L → ℝ => (n : ℝ)⁻¹ * ∑ ℓ : Fin L,
      ((V ℓ : ℝ) - (n : ℝ) * q ℓ) ^ 2 / (q ℓ + c)) =
      fun q => ∑ ℓ : Fin L, (n : ℝ)⁻¹ * (((V ℓ : ℝ) - (n : ℝ) * q ℓ) ^ 2 / (q ℓ + c)) by
    ext q; exact Finset.mul_sum _ _ _]
  refine HasFDerivAt.fun_sum fun ℓ _ => ?_
  simpa [Function.comp_def, smul_eq_mul] using
    (hasDerivAt_quadOverShift n (V ℓ) c hn (hp ℓ)).comp_hasFDerivAt p
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ) ℓ).hasFDerivAt

/-- Exact partial derivative of `objAsym n V` in coordinate `ℓ` at `p` with `p ℓ ≠ 0`
(matching Algorithm 5 line 1477 of `arXiv:2209.02064v1`). -/
theorem hasDerivAt_objAsym_coord {L n : ℕ} (hn : 0 < n) (V : Fin L → ℕ) {p : Fin L → ℝ}
    (ℓ : Fin L) (hpℓ : p ℓ ≠ 0) :
    HasDerivAt (fun t => objAsym n V (Function.update p ℓ t))
      ((n : ℝ) - (V ℓ : ℝ) ^ 2 / ((n : ℝ) * p ℓ ^ 2)) (p ℓ) := by
  rw [show (fun t => objAsym n V (Function.update p ℓ t)) = fun t =>
      (n : ℝ)⁻¹ * ∑ j : Fin L, ((V j : ℝ) - (n : ℝ) * Function.update p ℓ t j) ^ 2 /
        (Function.update p ℓ t j + 0) by ext t; simp [objAsym_def]]
  convert hasDerivAt_quadOverShift_sum_coord hn V 0 ℓ (by simpa using hpℓ) using 1
  field_simp [(Nat.cast_pos.mpr hn).ne', hpℓ]; ring

/-- Exact Fréchet derivative of `objAsym n V` at any `p` with `∀ ℓ, p ℓ ≠ 0`. -/
theorem hasFDerivAt_objAsym {L n : ℕ} (hn : 0 < n) (V : Fin L → ℕ) {p : Fin L → ℝ}
    (hp : ∀ ℓ, p ℓ ≠ 0) :
    HasFDerivAt (objAsym n V)
      (∑ ℓ : Fin L, ((n : ℝ) - (V ℓ : ℝ) ^ 2 / ((n : ℝ) * p ℓ ^ 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ) ℓ) p := by
  rw [show objAsym n V = fun q => (n : ℝ)⁻¹ * ∑ ℓ : Fin L,
      ((V ℓ : ℝ) - (n : ℝ) * q ℓ) ^ 2 / (q ℓ + 0) by ext q; simp [objAsym_def]]
  have hd := hasFDerivAt_quadOverShift_sum hn V 0 (fun ℓ => by simpa using hp ℓ)
  convert hd using 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  congr 1; field_simp [(Nat.cast_pos.mpr hn).ne', hp ℓ]; ring

/-- Exact partial derivative of `objFinite n V` in coordinate `ℓ` at `p` with `p ℓ + (L : ℝ)⁻¹ ≠ 0`
(note the squared denominator `(p ℓ + 1 / L)^2`). -/
theorem hasDerivAt_objFinite_coord {L n : ℕ} (hn : 0 < n) (V : Fin L → ℕ) {p : Fin L → ℝ}
    (ℓ : Fin L) (hpℓ : p ℓ + (L : ℝ)⁻¹ ≠ 0) :
    HasDerivAt (fun t => objFinite n V (Function.update p ℓ t))
      (((n : ℝ) * p ℓ - (V ℓ : ℝ)) * ((n : ℝ) * p ℓ + (V ℓ : ℝ) + 2 * (n : ℝ) / (L : ℝ)) /
        ((n : ℝ) * (p ℓ + (L : ℝ)⁻¹) ^ 2)) (p ℓ) := by
  rw [show (fun t => objFinite n V (Function.update p ℓ t)) = fun t =>
      (n : ℝ)⁻¹ * ∑ j : Fin L, ((V j : ℝ) - (n : ℝ) * Function.update p ℓ t j) ^ 2 /
        (Function.update p ℓ t j + (L : ℝ)⁻¹) by ext t; exact objFinite_def n V _]
  convert hasDerivAt_quadOverShift_sum_coord hn V (L : ℝ)⁻¹ ℓ hpℓ using 1
  simp only [div_eq_mul_inv]

/-- Exact Fréchet derivative of `objFinite n V` at any `p` with `∀ ℓ, p ℓ + (L : ℝ)⁻¹ ≠ 0`. -/
theorem hasFDerivAt_objFinite {L n : ℕ} (hn : 0 < n) (V : Fin L → ℕ) {p : Fin L → ℝ}
    (hp : ∀ ℓ, p ℓ + (L : ℝ)⁻¹ ≠ 0) :
    HasFDerivAt (objFinite n V)
      (∑ ℓ : Fin L,
        (((n : ℝ) * p ℓ - (V ℓ : ℝ)) * ((n : ℝ) * p ℓ + (V ℓ : ℝ) + 2 * (n : ℝ) / (L : ℝ)) /
          ((n : ℝ) * (p ℓ + (L : ℝ)⁻¹) ^ 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ) ℓ) p := by
  rw [show objFinite n V = fun q => (n : ℝ)⁻¹ * ∑ ℓ : Fin L,
      ((V ℓ : ℝ) - (n : ℝ) * q ℓ) ^ 2 / (q ℓ + (L : ℝ)⁻¹) by ext q; exact objFinite_def n V q]
  convert hasFDerivAt_quadOverShift_sum hn V (L : ℝ)⁻¹ hp using 3
  simp only [div_eq_mul_inv]

private lemma fw_gap_of_hasFDerivAt {f : ℝ → ℝ} {L : ℕ} {τ : ℝ} {D : Set (Fin L → ℝ)}
    {g : (Fin L → ℝ) → ℝ} (hg : ConvexOn ℝ D g) {p pStar q : Fin L → ℝ}
    (hpD : p ∈ D) (hpStarD : pStar ∈ D) (hpStar : pStar ∈ fDivBall f L τ)
    (grad : Fin L → ℝ) (hfd : HasFDerivAt g (∑ ℓ : Fin L,
      grad ℓ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ) ℓ) p)
    (hq : IsMinOn (fun q' : Fin L → ℝ => ∑ ℓ, q' ℓ * grad ℓ) (fDivBall f L τ) q) :
    g p - g pStar ≤ ∑ ℓ : Fin L, (p ℓ - q ℓ) * grad ℓ := by
  let g' : StrongDual ℝ (Fin L → ℝ) :=
    ∑ ℓ : Fin L, grad ℓ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ) ℓ
  have hline : HasDerivAt (fun t : ℝ => p + t • (pStar - p)) (pStar - p) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) p).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (pStar - p))
  have hcomp : HasDerivAt (fun t : ℝ => g (p + t • (pStar - p))) (g' (pStar - p)) 0 :=
    (by simpa using hfd : HasFDerivAt g g' (p + (0 : ℝ) • (pStar - p))).comp_hasDerivAt 0 hline
  have hsub : g' (pStar - p) ≤ g pStar - g p := by
    refine le_of_tendsto (by simpa [sub_zero, smul_eq_mul, div_eq_inv_mul] using
        hcomp.tendsto_slope_zero_right) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hg.2 hpD hpStarD (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hmem : (1 - t) • p + t • pStar = p + t • (pStar - p) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hmem] at hconv
    simp only [smul_eq_mul] at hconv
    rw [← div_eq_inv_mul, div_le_iff₀ ht.1]
    linarith [show (1 - t) * g p + t * g pStar - g p = t * (g pStar - g p) by ring]
  have hlin : g' (pStar - p) = ∑ ℓ : Fin L, (pStar ℓ - p ℓ) * grad ℓ := by
    simp [g', sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul,
      mul_comm]
  have h1 : ∑ ℓ : Fin L, (p ℓ - pStar ℓ) * grad ℓ ≤ ∑ ℓ : Fin L, (p ℓ - q ℓ) * grad ℓ := by
    have hq_le : ∑ ℓ : Fin L, q ℓ * grad ℓ ≤ ∑ ℓ : Fin L, pStar ℓ * grad ℓ := hq hpStar
    simp only [sub_mul, Finset.sum_sub_distrib]; linarith [hq_le]
  have hneg : ∑ ℓ : Fin L, (p ℓ - pStar ℓ) * grad ℓ = -∑ ℓ : Fin L, (pStar ℓ - p ℓ) * grad ℓ := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun ℓ _ => by ring
  linarith [hsub, hlin, h1, hneg]

/-- Frank–Wolfe duality gap bound for `objFinite` on `fDivBall f L τ`. -/
theorem frankWolfe_gap_objFinite {f : ℝ → ℝ} {L n : ℕ} (hL : 0 < L) (hn : 0 < n)
    (V : Fin L → ℕ) {τ : ℝ} {p pStar q : Fin L → ℝ}
    (hp : p ∈ fDivBall f L τ) (hpStar : pStar ∈ fDivBall f L τ)
    (hq : IsMinOn (fun q' : Fin L → ℝ => ∑ ℓ, q' ℓ *
      (((n : ℝ) * p ℓ - (V ℓ : ℝ)) * ((n : ℝ) * p ℓ + (V ℓ : ℝ) + 2 * (n : ℝ) / (L : ℝ)) /
        ((n : ℝ) * (p ℓ + (L : ℝ)⁻¹) ^ 2))) (fDivBall f L τ) q) :
    objFinite n V p - objFinite n V pStar ≤
      ∑ ℓ : Fin L, (p ℓ - q ℓ) *
        (((n : ℝ) * p ℓ - (V ℓ : ℝ)) * ((n : ℝ) * p ℓ + (V ℓ : ℝ) + 2 * (n : ℝ) / (L : ℝ)) /
          ((n : ℝ) * (p ℓ + (L : ℝ)⁻¹) ^ 2)) :=
  fw_gap_of_hasFDerivAt (convexOn_objFinite n V) (mem_fDivBall_iff.mp hp).1
    (mem_fDivBall_iff.mp hpStar).1 hpStar _ (hasFDerivAt_objFinite hn V fun ℓ =>
      (add_pos_of_nonneg_of_pos ((mem_fDivBall_iff.mp hp).1 ℓ)
        (inv_pos.mpr (Nat.cast_pos.mpr hL))).ne') hq

/-- Frank–Wolfe duality gap bound for `objAsym` on `fDivBallPos f L τ`. -/
theorem frankWolfe_gap_objAsym {f : ℝ → ℝ} {L n : ℕ} (hn : 0 < n) (V : Fin L → ℕ)
    {τ : ℝ} {p pStar q : Fin L → ℝ}
    (hp : p ∈ fDivBallPos f L τ) (hpStar : pStar ∈ fDivBallPos f L τ)
    (hq : IsMinOn (fun q' : Fin L → ℝ =>
      ∑ ℓ, q' ℓ * ((n : ℝ) - (V ℓ : ℝ) ^ 2 / ((n : ℝ) * p ℓ ^ 2))) (fDivBall f L τ) q) :
    objAsym n V p - objAsym n V pStar ≤
      ∑ ℓ : Fin L, (p ℓ - q ℓ) * ((n : ℝ) - (V ℓ : ℝ) ^ 2 / ((n : ℝ) * p ℓ ^ 2)) :=
  fw_gap_of_hasFDerivAt (convexOn_objAsym n V) (mem_fDivBallPos_iff.mp hp).2
    (mem_fDivBallPos_iff.mp hpStar).2 (mem_fDivBallPos_iff.mp hpStar).1 _
    (hasFDerivAt_objAsym hn V fun ℓ => ((mem_fDivBallPos_iff.mp hp).2 ℓ).ne') hq

/-- **Erratum (Section 5, line 1444):** The displayed gradient of `g^asym` prints
`n - V_ℓ / (n * p_ℓ^2)` (missing the square on `V_ℓ`; Algorithm 5 line 1477 correctly prints
`V_ℓ^2`). At `L = 2`, `n = 2`, `V = ![2, 0]`, `p = ![1/2, 1/2]`, the true derivative is `-6`,
whereas the displayed formula evaluates to `-2`. -/
theorem erratum_grad_asym_missing_sq :
    let V : Fin 2 → ℕ := ![2, 0]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let n : ℕ := 2
    p ∈ fDivBallPos (fun t => (t - 1) ^ 2) 2 0 ∧ ∑ ℓ : Fin 2, V ℓ = n ∧
      HasDerivAt (fun t => objAsym n V (Function.update p 0 t)) (-6) (p 0) ∧
      (n : ℝ) - (V 0 : ℝ) / ((n : ℝ) * p 0 ^ 2) = -2 ∧ (-2 : ℝ) ≠ -6 := by
  intro V p n
  refine ⟨mem_fDivBallPos_iff.mpr ⟨mem_fDivBall_iff.mpr ⟨fun ℓ => by fin_cases ℓ <;> norm_num [p],
      by simp [Fin.sum_univ_two, p]; norm_num, by simp [Fin.sum_univ_two, p]⟩,
      fun ℓ => by fin_cases ℓ <;> norm_num [p]⟩,
    by simp [Fin.sum_univ_two, V, n], ?_, by norm_num [V, p, n], by norm_num⟩
  convert hasDerivAt_objAsym_coord (p := p) (by norm_num : 0 < n) V 0 (by norm_num [p]) using 1
  norm_num [V, p, n]

/-- **Erratum (Section 5, line 1444 & Algorithm 4, line 1454):** Both formulas for `∇ g^finite`
omit the square in `(p_ℓ + 1/L)^2`. At `L = 2`, `n = 2`, `V = ![2, 0]`, `p = ![1/4, 3/4]`, the
true derivative in coordinate `0` is `-6`, whereas the printed formula gives `-9/2`. -/
theorem erratum_grad_finite_missing_sq :
    let V : Fin 2 → ℕ := ![2, 0]
    let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let n : ℕ := 2
    p ∈ fDivBallPos (fun t => (t - 1) ^ 2) 2 (1 / 4) ∧ ∑ ℓ : Fin 2, V ℓ = n ∧
      HasDerivAt (fun t => objFinite n V (Function.update p 0 t)) (-6) (p 0) ∧
      ((n : ℝ) * p 0 - (V 0 : ℝ)) * ((n : ℝ) * p 0 + (V 0 : ℝ) + 2 * (n : ℝ) / (2 : ℝ)) /
        ((n : ℝ) * (p 0 + (2 : ℝ)⁻¹)) = -9 / 2 ∧ (-9 / 2 : ℝ) ≠ -6 := by
  intro V p n
  refine ⟨mem_fDivBallPos_iff.mpr ⟨mem_fDivBall_iff.mpr ⟨fun ℓ => by fin_cases ℓ <;> norm_num [p],
      by simp [Fin.sum_univ_two, p]; norm_num, by simp [Fin.sum_univ_two, p]; norm_num⟩,
      fun ℓ => by fin_cases ℓ <;> norm_num [p]⟩,
    by simp [Fin.sum_univ_two, V, n], ?_, by norm_num [V, p, n], by norm_num⟩
  convert hasDerivAt_objFinite_coord (p := p) (by norm_num : 0 < n) V 0
    (by norm_num [p]) using 1
  norm_num [V, p, n]

/-- **Erratum (Algorithm 4, line 1465):** The return line of Algorithm 4 prints `(p_ℓ + 1/L)^2` in
the denominator of `U_τ^finite` instead of `(p_ℓ + 1/L)`. At `L = 2`, `n = 2`, `V = ![2, 0]`,
`p = ![1/4, 3/4]`, `objFinite 2 V p = 12/5` whereas the return formula gives `68/25`. -/
theorem erratum_alg4_return_extra_sq :
    let V : Fin 2 → ℕ := ![2, 0]
    let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let n : ℕ := 2
    objFinite n V p = 12 / 5 ∧
      (n : ℝ)⁻¹ * ∑ ℓ : Fin 2, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / (p ℓ + (2 : ℝ)⁻¹) ^ 2 =
        68 / 25 ∧ (68 / 25 : ℝ) ≠ 12 / 5 := by
  intro V p n
  exact ⟨by simp [objFinite_def, Fin.sum_univ_two, V, p, n]; norm_num,
    by simp [Fin.sum_univ_two, V, p, n]; norm_num, by norm_num⟩

/-- **Erratum (Algorithm 5, line 1488):** The return line of Algorithm 5 prints `p_ℓ^2` in the
denominator of `U_τ^asym` instead of `p_ℓ`. At `L = 2`, `n = 2`, `V = ![2, 0]`, `p = ![1/2, 1/2]`,
`objAsym 2 V p = 2` whereas the return formula gives `4`. -/
theorem erratum_alg5_return_extra_sq :
    let V : Fin 2 → ℕ := ![2, 0]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let n : ℕ := 2
    objAsym n V p = 2 ∧
      (n : ℝ)⁻¹ * ∑ ℓ : Fin 2, ((V ℓ : ℝ) - (n : ℝ) * p ℓ) ^ 2 / p ℓ ^ 2 = 4 ∧
      (4 : ℝ) ≠ 2 := by
  intro V p n
  exact ⟨by simp [objAsym_def, Fin.sum_univ_two, V, p, n]; norm_num,
    by simp [Fin.sum_univ_two, V, p, n]; norm_num, by norm_num⟩

/-- At `τ = 0`, for any strictly convex `f` on `[0, ∞)` with `f 1 = 0` and `0 < L`,
`fDivBall f L 0` and `fDivBallPos f L 0` both equal `{fun _ => (L : ℝ)⁻¹}`. -/
theorem fDivBall_zero_eq_singleton {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ici (0 : ℝ)) f)
    (hf1 : f 1 = 0) {L : ℕ} (hL : 0 < L) :
    fDivBall f L 0 = {fun _ => (L : ℝ)⁻¹} ∧ fDivBallPos f L 0 = {fun _ => (L : ℝ)⁻¹} := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hunif : (fun _ : Fin L => (L : ℝ)⁻¹) ∈ fDivBallPos f L 0 := mem_fDivBallPos_iff.mpr
    ⟨mem_fDivBall_iff.mpr ⟨fun _ => inv_nonneg.mpr hL_pos.le, by simp [hL_pos.ne'],
      by simp [mul_inv_cancel₀ hL_pos.ne', hf1]⟩, fun _ => inv_pos.mpr hL_pos⟩
  have huniq : ∀ p ∈ fDivBall f L 0, p = fun _ => (L : ℝ)⁻¹ := fun p hp => by
    rw [mem_fDivBall_iff] at hp
    have havg : ∑ ℓ : Fin L, (L : ℝ)⁻¹ • ((L : ℝ) * p ℓ) = 1 := by
      simp [smul_eq_mul, inv_mul_cancel_left₀ hL_pos.ne', hp.2.1]
    have hle : ∑ ℓ : Fin L, (L : ℝ)⁻¹ • f ((L : ℝ) * p ℓ) ≤
        f (∑ ℓ : Fin L, (L : ℝ)⁻¹ • ((L : ℝ) * p ℓ)) := by
      rw [havg, hf1]; simpa [smul_eq_mul, Finset.mul_sum] using hp.2.2
    have heq := hf.eq_of_le_map_sum (fun _ _ => inv_pos.mpr hL_pos) (by simp [hL_pos.ne'])
      (fun ℓ _ => mul_nonneg hL_pos.le (hp.1 ℓ)) hle
    ext ℓ
    have hconst : ∀ j : Fin L, p j = p ℓ := fun j =>
      mul_left_cancel₀ hL_pos.ne' (heq (Finset.mem_univ j) (Finset.mem_univ ℓ))
    have hsum_p : (L : ℝ) * p ℓ = 1 := by
      simpa [hconst, Finset.sum_const, nsmul_eq_mul] using hp.2.1
    exact eq_inv_of_mul_eq_one_right hsum_p
  exact ⟨Set.Subset.antisymm (fun p hp => huniq p hp)
      (Set.singleton_subset_iff.mpr (mem_fDivBallPos_iff.mp hunif).1),
    Set.Subset.antisymm (fun p hp => huniq p (mem_fDivBallPos_iff.mp hp).1)
      (Set.singleton_subset_iff.mpr hunif)⟩

/-- Exact specialization of `uAsym` at `τ = 0` (Example 1, Equation (1081)). -/
theorem uAsym_zero_eq {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ici (0 : ℝ)) f) (hf1 : f 1 = 0)
    {L : ℕ} (hL : 0 < L) (n : ℕ) (V : Fin L → ℕ) :
    uAsym f n 0 V = ((L : ℝ) / (n : ℝ)) * ∑ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) / (L : ℝ)) ^ 2 := by
  rw [uAsym_def, (fDivBall_zero_eq_singleton hf hf1 hL).2, Set.image_singleton, csInf_singleton,
    objAsym_def, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by field_simp [(Nat.cast_pos.mpr hL).ne']

/-- Exact specialization of `uFinite` at `τ = 0`: `(L / (2 * n)) * ∑ (V_ℓ - n / L)^2`. -/
theorem uFinite_zero_eq {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ici (0 : ℝ)) f) (hf1 : f 1 = 0)
    {L : ℕ} (hL : 0 < L) (n : ℕ) (V : Fin L → ℕ) :
    uFinite f n 0 V =
      ((L : ℝ) / (2 * (n : ℝ))) * ∑ ℓ : Fin L, ((V ℓ : ℝ) - (n : ℝ) / (L : ℝ)) ^ 2 := by
  rw [uFinite_def, (fDivBall_zero_eq_singleton hf hf1 hL).1, Set.image_singleton, csInf_singleton,
    objFinite_def, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by field_simp [(Nat.cast_pos.mpr hL).ne']; ring

/-- **Erratum (Example 1, line 1081):** Equation (1081) prints
`U_0^finite(V) = (2L / n) ∑ (V_ℓ - n/L)^2`, which is off by a factor of `4` from
`(L / (2n)) ∑ (V_ℓ - n/L)^2`. At `L = 2`, `n = 2`, `V = ![2, 0]`, `f(t) = (t - 1)^2`,
`uFinite f 2 0 V = 1`, whereas the printed formula gives `4`. -/
theorem erratum_example1_uFinite_zero :
    let f : ℝ → ℝ := fun t => (t - 1) ^ 2
    let V : Fin 2 → ℕ := ![2, 0]
    let n : ℕ := 2
    uFinite f n 0 V = 1 ∧
      (2 * (2 : ℝ) / (n : ℝ)) * ∑ ℓ : Fin 2, ((V ℓ : ℝ) - (n : ℝ) / (2 : ℝ)) ^ 2 = 4 ∧
      (4 : ℝ) ≠ 1 := by
  intro f V n
  have hu := uFinite_zero_eq (strictConvexOn_sq_sub_one.subset (subset_univ _) (convex_Ici 0))
    (by norm_num [f]) (by norm_num : 0 < 2) n V
  exact ⟨by rw [hu]; simp [Fin.sum_univ_two, V, n]; norm_num,
    by simp [Fin.sum_univ_two, V, n]; norm_num, by norm_num⟩

end

end Papers.arxiv_2209_02064
