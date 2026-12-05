module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05017.BorderSets

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Certification of Positive Critical Border Points

This module formalizes the six positive critical border points determined in Subsections 4.1.1,
4.1.2, and 4.2 of Jan Kyzioł and Andrzej Okniński, *Asymmetric Duffing oscillator: jump manifold
and border set* (`arXiv:2203.05017v1`, `Duffing1-2-3-v6b.tex`,
lines 333–337, 433–441, and 503–521).

Using a compact-rectangle extremal-coordinate Fermat fold theorem combined with Hasse-derivative
Taylor polynomial barriers, we prove existence of genuine real double roots `(A₀, F₀)` and `(A₀, F)`
of `jumpFn` — and hence membership in `borderSet` — inside tight rational intervals matching every
printed value of `F₀^(2) ≈ 0.092075`, `F₀^(3) ≈ 0.738510`, `F₀^(4) ≈ 6.532092` (at
`(γ, ζ, F) = (0.0783, 0.025, 0.1)`) and `F^(2) ≈ 0.0269989`, `F^(3) ≈ 0.0779256`,
`F^(4) ≈ 0.5448595` with border amplitude `A₀ ≈ 1.238340` (at `(γ, ζ, F₀) = (0.0783, 0.025, 0.5)`).

## Main declarations

* `Papers.arxiv_2203_05017.exists_borderPoint_F0_2`,
  `Papers.arxiv_2203_05017.exists_borderPoint_F0_3`,
  `Papers.arxiv_2203_05017.exists_borderPoint_F0_4`:
  positive `F₀` border points at `(γ, ζ, F) = (0.0783, 0.025, 0.1)`.
* `Papers.arxiv_2203_05017.exists_borderPoint_F_2`,
  `Papers.arxiv_2203_05017.exists_borderPoint_F_3`,
  `Papers.arxiv_2203_05017.exists_borderPoint_F_4`:
  positive `F` border points at `(γ, ζ, F₀) = (0.0783, 0.025, 0.5)`, including the border amplitude
  `A₀ ∈ (1.238335, 1.238345)` of Subsection 4.1.2 and Subsection 4.2.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`):
  - Subsection 4.1.1 (lines 333–337) & Subsection 4.2 (lines 503–511):
    `Papers.arxiv_2203_05017.exists_borderPoint_F0_2`,
    `Papers.arxiv_2203_05017.exists_borderPoint_F0_3`,
    `Papers.arxiv_2203_05017.exists_borderPoint_F0_4`.
  - Subsection 4.1.2 (lines 433–441) & Subsection 4.2 (lines 513–521):
    `Papers.arxiv_2203_05017.exists_borderPoint_F_2`,
    `Papers.arxiv_2203_05017.exists_borderPoint_F_3`,
    `Papers.arxiv_2203_05017.exists_borderPoint_F_4`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_05017

open Polynomial

/-! ### 1. Compact-Rectangle Fold Theorem and Hasse-Derivative Taylor Barriers -/

private lemma upper_fold_rect {Φ : ℝ → ℝ → ℝ} {a₁ m a₂ b₁ b₂ : ℝ}
    (hm1 : a₁ < m) (hm2 : m < a₂) (hb : b₁ < b₂)
    (hcont : Continuous fun p : ℝ × ℝ ↦ Φ p.1 p.2)
    (hm_neg : Φ m b₁ < 0)
    (ha₁ : ∀ y ∈ Set.Icc b₁ b₂, 0 < Φ a₁ y)
    (ha₂ : ∀ y ∈ Set.Icc b₁ b₂, 0 < Φ a₂ y)
    (hb₂ : ∀ x ∈ Set.Icc a₁ a₂, 0 < Φ x b₂) :
    ∃ y ∈ Set.Ico b₁ b₂, ∃ x ∈ Set.Ioo a₁ a₂,
      Φ x y = 0 ∧ deriv (fun a ↦ Φ a y) x = 0 := by
  let S : Set (ℝ × ℝ) := (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂) ∩ {p | Φ p.1 p.2 = 0}
  have hS_compact : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_singleton.preimage hcont)
  have hS_nonempty : S.Nonempty := by
    have ha₁_pos : 0 < Φ a₁ b₁ := ha₁ b₁ ⟨le_rfl, hb.le⟩
    have hcont_b₁ : Continuous fun x ↦ Φ x b₁ := hcont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ :=
      intermediate_value_Icc' hm1.le hcont_b₁.continuousOn ⟨hm_neg.le, ha₁_pos.le⟩
    exact ⟨(x₀, b₁), ⟨⟨⟨hx₀_mem.1, hx₀_mem.2.trans hm2.le⟩, ⟨le_rfl, hb.le⟩⟩, hx₀_zero⟩⟩
  obtain ⟨⟨x₀, y₀⟩, hmem, hmax⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty continuous_snd.continuousOn
  rcases hmem with ⟨⟨hx₀, hy₀⟩, hzero⟩
  change x₀ ∈ Set.Icc a₁ a₂ at hx₀
  change y₀ ∈ Set.Icc b₁ b₂ at hy₀
  change Φ x₀ y₀ = 0 at hzero
  have hx₀_ne₁ : x₀ ≠ a₁ := fun h ↦ by rw [h] at hzero; linarith [ha₁ y₀ hy₀]
  have hx₀_ne₂ : x₀ ≠ a₂ := fun h ↦ by rw [h] at hzero; linarith [ha₂ y₀ hy₀]
  have hx₀_oo : x₀ ∈ Set.Ioo a₁ a₂ :=
    ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hx₀_ne₁), lt_of_le_of_ne hx₀.2 hx₀_ne₂⟩
  have hy₀_ne₂ : y₀ ≠ b₂ := fun h ↦ by rw [h] at hzero; linarith [hb₂ x₀ hx₀]
  have hy₀_co : y₀ ∈ Set.Ico b₁ b₂ := ⟨hy₀.1, lt_of_le_of_ne hy₀.2 hy₀_ne₂⟩
  have hpos_above : ∀ x ∈ Set.Icc a₁ a₂, ∀ y' ∈ Set.Ioc y₀ b₂, 0 < Φ x y' := by
    intro x hx y' hy'
    by_contra! hle
    have hy'_cc : y' ∈ Set.Icc b₁ b₂ := ⟨hy₀.1.trans hy'.1.le, hy'.2⟩
    have hcont_x : Continuous fun a ↦ Φ a y' := hcont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨x', hx', h0'⟩ :=
      intermediate_value_Icc' hx.1 hcont_x.continuousOn ⟨hle, (ha₁ y' hy'_cc).le⟩
    have hmax' : y' ≤ y₀ :=
      isMaxOn_iff.mp hmax (x', y') ⟨⟨⟨hx'.1, hx'.2.trans hx.2⟩, hy'_cc⟩, h0'⟩
    linarith [hy'.1]
  have hnonneg : ∀ x ∈ Set.Icc a₁ a₂, 0 ≤ Φ x y₀ := by
    intro x hx
    by_contra! hneg
    have hcont_y : Continuous fun y ↦ Φ x y := hcont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨η, hη_pos, hη⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont_y continuous_const) y₀ hneg
    set step := min (η / 2) ((b₂ - y₀) / 2)
    have hstep_pos : 0 < step := lt_min (by linarith) (by linarith [hy₀_co.2])
    have hstep_le : step ≤ (b₂ - y₀) / 2 := min_le_right _ _
    have hy'_oc : y₀ + step ∈ Set.Ioc y₀ b₂ := ⟨by linarith, by linarith [hy₀_co.2]⟩
    have hdist : dist (y₀ + step) y₀ < η := by
      rw [Real.dist_eq, show y₀ + step - y₀ = step by ring, abs_of_pos hstep_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hneg_step : Φ x (y₀ + step) < 0 := hη (Metric.mem_ball.mpr hdist)
    linarith [hneg_step, hpos_above x hx (y₀ + step) hy'_oc]
  have hmin : IsLocalMin (fun a ↦ Φ a y₀) x₀ :=
    Filter.eventually_of_mem (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2) fun x hx ↦ by
      dsimp only; rw [hzero]; exact hnonneg x hx
  exact ⟨y₀, hy₀_co, x₀, hx₀_oo, hzero, hmin.deriv_eq_zero⟩

private lemma lower_fold_rect {Φ : ℝ → ℝ → ℝ} {a₁ m a₂ b₁ b₂ : ℝ}
    (hm1 : a₁ < m) (hm2 : m < a₂) (hb : b₁ < b₂)
    (hcont : Continuous fun p : ℝ × ℝ ↦ Φ p.1 p.2)
    (hm_neg : Φ m b₂ < 0)
    (ha₁ : ∀ y ∈ Set.Icc b₁ b₂, 0 < Φ a₁ y)
    (ha₂ : ∀ y ∈ Set.Icc b₁ b₂, 0 < Φ a₂ y)
    (hb₁ : ∀ x ∈ Set.Icc a₁ a₂, 0 < Φ x b₁) :
    ∃ y ∈ Set.Ioc b₁ b₂, ∃ x ∈ Set.Ioo a₁ a₂,
      Φ x y = 0 ∧ deriv (fun a ↦ Φ a y) x = 0 := by
  let Ψ : ℝ → ℝ → ℝ := fun x z ↦ Φ x (-z)
  have hcontΨ : Continuous fun p : ℝ × ℝ ↦ Ψ p.1 p.2 :=
    hcont.comp (continuous_fst.prodMk continuous_snd.neg)
  obtain ⟨z, hz_mem, x, hx_mem, hz0, hdz⟩ :=
    upper_fold_rect hm1 hm2 (neg_lt_neg hb) hcontΨ (by simp [Ψ, hm_neg])
      (fun z hz ↦ ha₁ (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩)
      (fun z hz ↦ ha₂ (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩)
      (fun x hx ↦ by simpa [Ψ] using hb₁ x hx)
  exact ⟨-z, ⟨by linarith [hz_mem.2], by linarith [hz_mem.1]⟩, x, hx_mem, hz0, hdz⟩

private lemma cast_choose_eq (n k : ℕ) :
    (n.choose k : ℝ) =
      if k ≤ n then (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) else 0 := by
  split_ifs with h
  · exact Nat.cast_choose ℝ h
  · push Not at h; simp [Nat.choose_eq_zero_of_lt h]

private lemma taylor_pos_Icc_21 {P : ℝ[X]} {m δ : ℝ}
    (hdeg : P.natDegree ≤ 21) (hc2 : 0 ≤ (P.hasseDeriv 2).eval m)
    (hbound : |(P.hasseDeriv 1).eval m| * δ +
      ∑ k ∈ Finset.range 19, |(P.hasseDeriv (3 + k)).eval m| * δ ^ (3 + k) < P.eval m) :
    ∀ x ∈ Set.Icc (m - δ) (m + δ), 0 < P.eval x := by
  intro x hx
  set t := x - m
  have ht : |t| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [← Polynomial.taylor_eval_sub m P x]
  set Q := P.taylor m
  have hQ_deg : Q.natDegree < 22 := by
    have : Q.natDegree ≤ 21 := by simpa [Q] using hdeg
    omega
  rw [Q.eval_eq_sum_range' hQ_deg t, ← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ 22),
    Finset.sum_Ico_eq_sum_range]
  have hr3 : ∑ k ∈ Finset.range 3, Q.coeff k * t ^ k =
      P.eval m + (P.hasseDeriv 1).eval m * t + (P.hasseDeriv 2).eval m * t ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Q,
      Polynomial.taylor_coeff, Polynomial.hasseDeriv_zero, LinearMap.id_apply]
    ring
  rw [hr3]
  have h2_nonneg : 0 ≤ (P.hasseDeriv 2).eval m * t ^ 2 := mul_nonneg hc2 (sq_nonneg t)
  have h1_low : -(|(P.hasseDeriv 1).eval m| * δ) ≤ (P.hasseDeriv 1).eval m * t := by
    have habs : |(P.hasseDeriv 1).eval m * t| ≤ |(P.hasseDeriv 1).eval m| * δ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    linarith [neg_abs_le ((P.hasseDeriv 1).eval m * t)]
  have htail_low :
      -(∑ k ∈ Finset.range 19, |(P.hasseDeriv (3 + k)).eval m| * δ ^ (3 + k)) ≤
        ∑ k ∈ Finset.range (22 - 3), Q.coeff (3 + k) * t ^ (3 + k) := by
    rw [show 22 - 3 = 19 by rfl, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show Q.coeff (3 + k) = (P.hasseDeriv (3 + k)).eval m from Polynomial.taylor_coeff m P _]
    have habs : |(P.hasseDeriv (3 + k)).eval m * t ^ (3 + k)| ≤
        |(P.hasseDeriv (3 + k)).eval m| * δ ^ (3 + k) := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht _) (abs_nonneg _)
    linarith [neg_abs_le ((P.hasseDeriv (3 + k)).eval m * t ^ (3 + k))]
  linarith

private lemma taylor_pos_Icc_deg {Q : ℝ[X]} {d : ℕ} {c δ : ℝ}
    (hdeg : Q.natDegree ≤ d)
    (hbound : ∑ k ∈ Finset.range d, |(Q.hasseDeriv (1 + k)).eval c| * δ ^ (1 + k) < Q.eval c) :
    ∀ y ∈ Set.Icc (c - δ) (c + δ), 0 < Q.eval y := by
  intro y hy
  set t := y - c
  have ht : |t| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [← Polynomial.taylor_eval_sub c Q y]
  set R := Q.taylor c
  have hR_deg : R.natDegree < d + 1 := by
    have : R.natDegree ≤ d := by simpa [R] using hdeg
    omega
  rw [R.eval_eq_sum_range' hR_deg t, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ d + 1),
    Finset.sum_Ico_eq_sum_range]
  have hr1 : ∑ k ∈ Finset.range 1, R.coeff k * t ^ k = Q.eval c := by simp [R]
  rw [hr1, show d + 1 - 1 = d by omega]
  have htail_low :
      -(∑ k ∈ Finset.range d, |(Q.hasseDeriv (1 + k)).eval c| * δ ^ (1 + k)) ≤
        ∑ k ∈ Finset.range d, R.coeff (1 + k) * t ^ (1 + k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show R.coeff (1 + k) = (Q.hasseDeriv (1 + k)).eval c from Polynomial.taylor_coeff c Q _]
    have habs : |(Q.hasseDeriv (1 + k)).eval c * t ^ (1 + k)| ≤
        |(Q.hasseDeriv (1 + k)).eval c| * δ ^ (1 + k) := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht _) (abs_nonneg _)
    linarith [neg_abs_le ((Q.hasseDeriv (1 + k)).eval c * t ^ (1 + k))]
  linarith

private noncomputable def jumpPolyF0 (A₀ γ ζ F : ℝ) : ℝ[X] :=
  monomial 7 (8 * ζ ^ 2) +
    monomial 6 (-152 * γ * ζ ^ 2 * A₀ ^ 3) +
    monomial 5 (528 * γ ^ 2 * ζ ^ 2 * A₀ ^ 6 - 6 * F ^ 2 * γ * A₀ ^ 2) +
    monomial 4 (3248 * γ ^ 3 * ζ ^ 2 * A₀ ^ 9 + 138 * F ^ 2 * γ ^ 2 * A₀ ^ 5 +
      24 * F ^ 2 * γ * ζ ^ 2 * A₀ ^ 3) +
    monomial 3 (-15512 * γ ^ 4 * ζ ^ 2 * A₀ ^ 12 - 978 * F ^ 2 * γ ^ 3 * A₀ ^ 8 -
      240 * F ^ 2 * γ ^ 2 * ζ ^ 2 * A₀ ^ 6) +
    monomial 2 (23880 * γ ^ 5 * ζ ^ 2 * A₀ ^ 15 + 2166 * F ^ 2 * γ ^ 4 * A₀ ^ 11 -
      72 * F ^ 2 * γ ^ 3 * ζ ^ 2 * A₀ ^ 9 + 9 * F ^ 4 * γ ^ 2 * A₀ ^ 5) +
    monomial 1 (-16000 * γ ^ 6 * ζ ^ 2 * A₀ ^ 18 - 1920 * F ^ 2 * γ ^ 5 * A₀ ^ 14 +
      768 * F ^ 2 * γ ^ 4 * ζ ^ 2 * A₀ ^ 12 + 36 * F ^ 4 * γ ^ 3 * A₀ ^ 8) +
    monomial 0 (4000 * γ ^ 7 * ζ ^ 2 * A₀ ^ 21 + 600 * F ^ 2 * γ ^ 6 * A₀ ^ 17 -
      480 * F ^ 2 * γ ^ 5 * ζ ^ 2 * A₀ ^ 15 + 36 * F ^ 4 * γ ^ 4 * A₀ ^ 11)

private lemma eval_jumpPolyF0 (A₀ γ ζ F F₀ : ℝ) :
    (jumpPolyF0 A₀ γ ζ F).eval F₀ = jumpFn A₀ γ ζ F F₀ := by
  rw [jumpPolyF0, jumpFn_def, jumpPolyA0_def]
  simp only [eval_add, eval_monomial, eval_mul, eval_C, eval_pow, eval_X]; ring

private lemma natDegree_jumpPolyF0_le (A₀ γ ζ F : ℝ) :
    (jumpPolyF0 A₀ γ ζ F).natDegree ≤ 7 := by
  rw [jumpPolyF0]
  repeat
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_monomial_le _).trans (by omega)))
  exact (natDegree_monomial_le _).trans (by omega)

private noncomputable def jumpPolyF (A₀ γ ζ F₀ : ℝ) : ℝ[X] :=
  monomial 4 (9 * γ ^ 2 * A₀ ^ 5 * (2 * γ * A₀ ^ 3 + F₀) ^ 2) +
    monomial 2 (6 * γ * A₀ ^ 2 * (γ * A₀ ^ 3 - F₀) ^ 3 * (10 * γ * A₀ ^ 3 - F₀) ^ 2 -
      24 * γ * ζ ^ 2 * A₀ ^ 3 * (γ * A₀ ^ 3 - F₀) ^ 2 * (10 * γ * A₀ ^ 3 - F₀) *
        (2 * γ * A₀ ^ 3 + F₀)) +
    monomial 0 (8 * ζ ^ 2 * (γ * A₀ ^ 3 - F₀) ^ 4 * (10 * γ * A₀ ^ 3 - F₀) ^ 2 *
      (5 * γ * A₀ ^ 3 + F₀))

private lemma eval_jumpPolyF (A₀ γ ζ F F₀ : ℝ) :
    (jumpPolyF A₀ γ ζ F₀).eval F = jumpFn A₀ γ ζ F F₀ := by
  rw [jumpPolyF, jumpFn_eq_factored]; simp only [eval_add, eval_monomial]; ring

private lemma natDegree_jumpPolyF_le (A₀ γ ζ F₀ : ℝ) :
    (jumpPolyF A₀ γ ζ F₀).natDegree ≤ 4 := by
  rw [jumpPolyF]
  repeat
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_monomial_le _).trans (by omega)))
  exact (natDegree_monomial_le _).trans (by omega)

private lemma continuous_jumpFn_A0_F0 (γ ζ F : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ jumpFn p.1 γ ζ F p.2 := by
  simp_rw [jumpFn_eq_factored]; fun_prop

private lemma continuous_jumpFn_A0_F (γ ζ F₀ : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ jumpFn p.1 γ ζ p.2 F₀ := by
  simp_rw [jumpFn_eq_factored]; fun_prop

private lemma certify_lower_F0 {γ ζ F a₁ m a₂ δa b₁ b₂ cb δb y_lo y_hi : ℝ}
    (h : a₁ = m - δa ∧ a₂ = m + δa ∧ 0 < δa ∧ b₁ = cb - δb ∧ b₂ = cb + δb ∧ 0 < δb ∧
      y_lo ≤ b₁ ∧ b₂ < y_hi ∧ jumpFn m γ ζ F b₂ < 0 ∧
      (∑ k ∈ Finset.range 7,
        |((jumpPolyF0 a₁ γ ζ F).hasseDeriv (1 + k)).eval cb| * δb ^ (1 + k) <
          (jumpPolyF0 a₁ γ ζ F).eval cb) ∧
      (∑ k ∈ Finset.range 7,
        |((jumpPolyF0 a₂ γ ζ F).hasseDeriv (1 + k)).eval cb| * δb ^ (1 + k) <
          (jumpPolyF0 a₂ γ ζ F).eval cb) ∧
      0 ≤ ((jumpPolyA0 γ ζ F b₁).hasseDeriv 2).eval m ∧
      (|((jumpPolyA0 γ ζ F b₁).hasseDeriv 1).eval m| * δa +
        ∑ k ∈ Finset.range 19,
          |((jumpPolyA0 γ ζ F b₁).hasseDeriv (3 + k)).eval m| * δa ^ (3 + k) <
        (jumpPolyA0 γ ζ F b₁).eval m)) :
    ∃ F₀ ∈ Set.Ioo y_lo y_hi, ∃ A₀ ∈ Set.Ioo a₁ a₂,
      jumpFn A₀ γ ζ F F₀ = 0 ∧ deriv (fun a ↦ jumpFn a γ ζ F F₀) A₀ = 0 ∧
        (γ, ζ, F, F₀) ∈ borderSet := by
  rcases h with ⟨ha₁, ha₂, hδa, hb₁, hb₂, hδb, hlo, hhi, hm, hba₁, hba₂, hc2, hbb₁⟩
  obtain ⟨F₀, hF₀, A₀, hA₀, hJ, hdJ⟩ :=
    lower_fold_rect (Φ := fun a y ↦ jumpFn a γ ζ F y)
      (a₁ := a₁) (m := m) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
      (by linarith) (by linarith) (by linarith) (continuous_jumpFn_A0_F0 γ ζ F) hm
      (fun y hy ↦ by
        rw [← eval_jumpPolyF0]; subst hb₁; subst hb₂
        exact taylor_pos_Icc_deg (natDegree_jumpPolyF0_le ..) hba₁ y hy)
      (fun y hy ↦ by
        rw [← eval_jumpPolyF0]; subst hb₁; subst hb₂
        exact taylor_pos_Icc_deg (natDegree_jumpPolyF0_le ..) hba₂ y hy)
      (fun x hx ↦ by
        rw [jumpFn_def]; subst ha₁; subst ha₂
        exact taylor_pos_Icc_21 (natDegree_jumpPolyA0_le ..) hc2 hbb₁ x hx)
  exact ⟨F₀, ⟨by linarith [hF₀.1], by linarith [hF₀.2]⟩, A₀, hA₀, hJ, hdJ,
    mem_borderSet_of_double_root hJ hdJ⟩

private lemma certify_upper_F0 {γ ζ F a₁ m a₂ δa b₁ b₂ cb δb y_lo y_hi : ℝ}
    (h : a₁ = m - δa ∧ a₂ = m + δa ∧ 0 < δa ∧ b₁ = cb - δb ∧ b₂ = cb + δb ∧ 0 < δb ∧
      y_lo < b₁ ∧ b₂ ≤ y_hi ∧ jumpFn m γ ζ F b₁ < 0 ∧
      (∑ k ∈ Finset.range 7,
        |((jumpPolyF0 a₁ γ ζ F).hasseDeriv (1 + k)).eval cb| * δb ^ (1 + k) <
          (jumpPolyF0 a₁ γ ζ F).eval cb) ∧
      (∑ k ∈ Finset.range 7,
        |((jumpPolyF0 a₂ γ ζ F).hasseDeriv (1 + k)).eval cb| * δb ^ (1 + k) <
          (jumpPolyF0 a₂ γ ζ F).eval cb) ∧
      0 ≤ ((jumpPolyA0 γ ζ F b₂).hasseDeriv 2).eval m ∧
      (|((jumpPolyA0 γ ζ F b₂).hasseDeriv 1).eval m| * δa +
        ∑ k ∈ Finset.range 19,
          |((jumpPolyA0 γ ζ F b₂).hasseDeriv (3 + k)).eval m| * δa ^ (3 + k) <
        (jumpPolyA0 γ ζ F b₂).eval m)) :
    ∃ F₀ ∈ Set.Ioo y_lo y_hi, ∃ A₀ ∈ Set.Ioo a₁ a₂,
      jumpFn A₀ γ ζ F F₀ = 0 ∧ deriv (fun a ↦ jumpFn a γ ζ F F₀) A₀ = 0 ∧
        (γ, ζ, F, F₀) ∈ borderSet := by
  rcases h with ⟨ha₁, ha₂, hδa, hb₁, hb₂, hδb, hlo, hhi, hm, hba₁, hba₂, hc2, hbb₂⟩
  obtain ⟨F₀, hF₀, A₀, hA₀, hJ, hdJ⟩ :=
    upper_fold_rect (Φ := fun a y ↦ jumpFn a γ ζ F y)
      (a₁ := a₁) (m := m) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
      (by linarith) (by linarith) (by linarith) (continuous_jumpFn_A0_F0 γ ζ F) hm
      (fun y hy ↦ by
        rw [← eval_jumpPolyF0]; subst hb₁; subst hb₂
        exact taylor_pos_Icc_deg (natDegree_jumpPolyF0_le ..) hba₁ y hy)
      (fun y hy ↦ by
        rw [← eval_jumpPolyF0]; subst hb₁; subst hb₂
        exact taylor_pos_Icc_deg (natDegree_jumpPolyF0_le ..) hba₂ y hy)
      (fun x hx ↦ by
        rw [jumpFn_def]; subst ha₁; subst ha₂
        exact taylor_pos_Icc_21 (natDegree_jumpPolyA0_le ..) hc2 hbb₂ x hx)
  exact ⟨F₀, ⟨by linarith [hF₀.1], by linarith [hF₀.2]⟩, A₀, hA₀, hJ, hdJ,
    mem_borderSet_of_double_root hJ hdJ⟩

private lemma certify_lower_F {γ ζ F₀ a₁ m a₂ δa b₁ b₂ cb δb y_lo y_hi : ℝ}
    (h : a₁ = m - δa ∧ a₂ = m + δa ∧ 0 < δa ∧ b₁ = cb - δb ∧ b₂ = cb + δb ∧ 0 < δb ∧
      y_lo ≤ b₁ ∧ b₂ < y_hi ∧ jumpFn m γ ζ b₂ F₀ < 0 ∧
      (∑ k ∈ Finset.range 4,
        |((jumpPolyF a₁ γ ζ F₀).hasseDeriv (1 + k)).eval cb| * δb ^ (1 + k) <
          (jumpPolyF a₁ γ ζ F₀).eval cb) ∧
      (∑ k ∈ Finset.range 4,
        |((jumpPolyF a₂ γ ζ F₀).hasseDeriv (1 + k)).eval cb| * δb ^ (1 + k) <
          (jumpPolyF a₂ γ ζ F₀).eval cb) ∧
      0 ≤ ((jumpPolyA0 γ ζ b₁ F₀).hasseDeriv 2).eval m ∧
      (|((jumpPolyA0 γ ζ b₁ F₀).hasseDeriv 1).eval m| * δa +
        ∑ k ∈ Finset.range 19,
          |((jumpPolyA0 γ ζ b₁ F₀).hasseDeriv (3 + k)).eval m| * δa ^ (3 + k) <
        (jumpPolyA0 γ ζ b₁ F₀).eval m)) :
    ∃ F ∈ Set.Ioo y_lo y_hi, ∃ A₀ ∈ Set.Ioo a₁ a₂,
      jumpFn A₀ γ ζ F F₀ = 0 ∧ deriv (fun a ↦ jumpFn a γ ζ F F₀) A₀ = 0 ∧
        (γ, ζ, F, F₀) ∈ borderSet := by
  rcases h with ⟨ha₁, ha₂, hδa, hb₁, hb₂, hδb, hlo, hhi, hm, hba₁, hba₂, hc2, hbb₁⟩
  obtain ⟨F, hF, A₀, hA₀, hJ, hdJ⟩ :=
    lower_fold_rect (Φ := fun a y ↦ jumpFn a γ ζ y F₀)
      (a₁ := a₁) (m := m) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
      (by linarith) (by linarith) (by linarith) (continuous_jumpFn_A0_F γ ζ F₀) hm
      (fun y hy ↦ by
        rw [← eval_jumpPolyF]; subst hb₁; subst hb₂
        exact taylor_pos_Icc_deg (natDegree_jumpPolyF_le ..) hba₁ y hy)
      (fun y hy ↦ by
        rw [← eval_jumpPolyF]; subst hb₁; subst hb₂
        exact taylor_pos_Icc_deg (natDegree_jumpPolyF_le ..) hba₂ y hy)
      (fun x hx ↦ by
        rw [jumpFn_def]; subst ha₁; subst ha₂
        exact taylor_pos_Icc_21 (natDegree_jumpPolyA0_le ..) hc2 hbb₁ x hx)
  exact ⟨F, ⟨by linarith [hF.1], by linarith [hF.2]⟩, A₀, hA₀, hJ, hdJ,
    mem_borderSet_of_double_root hJ hdJ⟩

private lemma certify_upper_F {γ ζ F₀ a₁ m a₂ δa b₁ b₂ cb δb y_lo y_hi : ℝ}
    (h : a₁ = m - δa ∧ a₂ = m + δa ∧ 0 < δa ∧ b₁ = cb - δb ∧ b₂ = cb + δb ∧ 0 < δb ∧
      y_lo < b₁ ∧ b₂ ≤ y_hi ∧ jumpFn m γ ζ b₁ F₀ < 0 ∧
      (∑ k ∈ Finset.range 4,
        |((jumpPolyF a₁ γ ζ F₀).hasseDeriv (1 + k)).eval cb| * δb ^ (1 + k) <
          (jumpPolyF a₁ γ ζ F₀).eval cb) ∧
      (∑ k ∈ Finset.range 4,
        |((jumpPolyF a₂ γ ζ F₀).hasseDeriv (1 + k)).eval cb| * δb ^ (1 + k) <
          (jumpPolyF a₂ γ ζ F₀).eval cb) ∧
      0 ≤ ((jumpPolyA0 γ ζ b₂ F₀).hasseDeriv 2).eval m ∧
      (|((jumpPolyA0 γ ζ b₂ F₀).hasseDeriv 1).eval m| * δa +
        ∑ k ∈ Finset.range 19,
          |((jumpPolyA0 γ ζ b₂ F₀).hasseDeriv (3 + k)).eval m| * δa ^ (3 + k) <
        (jumpPolyA0 γ ζ b₂ F₀).eval m)) :
    ∃ F ∈ Set.Ioo y_lo y_hi, ∃ A₀ ∈ Set.Ioo a₁ a₂,
      jumpFn A₀ γ ζ F F₀ = 0 ∧ deriv (fun a ↦ jumpFn a γ ζ F F₀) A₀ = 0 ∧
        (γ, ζ, F, F₀) ∈ borderSet := by
  rcases h with ⟨ha₁, ha₂, hδa, hb₁, hb₂, hδb, hlo, hhi, hm, hba₁, hba₂, hc2, hbb₂⟩
  obtain ⟨F, hF, A₀, hA₀, hJ, hdJ⟩ :=
    upper_fold_rect (Φ := fun a y ↦ jumpFn a γ ζ y F₀)
      (a₁ := a₁) (m := m) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
      (by linarith) (by linarith) (by linarith) (continuous_jumpFn_A0_F γ ζ F₀) hm
      (fun y hy ↦ by
        rw [← eval_jumpPolyF]; subst hb₁; subst hb₂
        exact taylor_pos_Icc_deg (natDegree_jumpPolyF_le ..) hba₁ y hy)
      (fun y hy ↦ by
        rw [← eval_jumpPolyF]; subst hb₁; subst hb₂
        exact taylor_pos_Icc_deg (natDegree_jumpPolyF_le ..) hba₂ y hy)
      (fun x hx ↦ by
        rw [jumpFn_def]; subst ha₁; subst ha₂
        exact taylor_pos_Icc_21 (natDegree_jumpPolyA0_le ..) hc2 hbb₂ x hx)
  exact ⟨F, ⟨by linarith [hF.1], by linarith [hF.2]⟩, A₀, hA₀, hJ, hdJ,
    mem_borderSet_of_double_root hJ hdJ⟩

/-! ### 2. Certification of All Six Positive Numerical Border Points -/

/-- Existence of the positive border point `F₀ ∈ (0.092074, 0.092077)` with multiple-root amplitude
`A₀ ∈ (0.7038, 0.7058)` at the benchmark parameters `(0.0783, 0.025, 0.1)`. -/
theorem exists_borderPoint_F0_2 :
    ∃ F₀ ∈ Set.Ioo (92074 / 1000000 : ℝ) (92077 / 1000000),
      ∃ A₀ ∈ Set.Ioo (7038 / 10000 : ℝ) (7058 / 10000),
        jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 ∧
          deriv (fun a ↦ jumpFn a benchmarkGamma benchmarkZeta benchmarkF F₀) A₀ = 0 ∧
          (benchmarkGamma, benchmarkZeta, benchmarkF, F₀) ∈ borderSet := by
  refine certify_lower_F0 (m := 7048 / 10000) (δa := 1 / 1000)
    (b₁ := 92075 / 1000000) (b₂ := 92076 / 1000000) (cb := 184151 / 2000000) (δb := 1 / 2000000) ?_
  simp only [jumpFn_eq_factored, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    jumpPolyF0, jumpPolyA0_eq_monomial, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def,
    map_add, hasseDeriv_monomial, eval_add, eval_monomial, cast_choose_eq, Nat.factorial]
  norm_num

/-- Existence of the positive border point `F₀ ∈ (0.73849, 0.73852)` with multiple-root amplitude
`A₀ ∈ (0.8885, 0.8905)` at the benchmark parameters `(0.0783, 0.025, 0.1)`. -/
theorem exists_borderPoint_F0_3 :
    ∃ F₀ ∈ Set.Ioo (73849 / 100000 : ℝ) (73852 / 100000),
      ∃ A₀ ∈ Set.Ioo (8885 / 10000 : ℝ) (8905 / 10000),
        jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 ∧
          deriv (fun a ↦ jumpFn a benchmarkGamma benchmarkZeta benchmarkF F₀) A₀ = 0 ∧
          (benchmarkGamma, benchmarkZeta, benchmarkF, F₀) ∈ borderSet := by
  refine certify_upper_F0 (m := 8895 / 10000) (δa := 1 / 1000)
    (b₁ := 73850 / 100000) (b₂ := 73852 / 100000) (cb := 73851 / 100000) (δb := 1 / 100000) ?_
  simp only [jumpFn_eq_factored, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    jumpPolyF0, jumpPolyA0_eq_monomial, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def,
    map_add, hasseDeriv_monomial, eval_add, eval_monomial, cast_choose_eq, Nat.factorial]
  norm_num

/-- Existence of the positive border point `F₀ ∈ (6.53208, 6.53210)` with multiple-root amplitude
`A₀ ∈ (4.28997, 4.29017)` at the benchmark parameters `(0.0783, 0.025, 0.1)`. -/
theorem exists_borderPoint_F0_4 :
    ∃ F₀ ∈ Set.Ioo (653208 / 100000 : ℝ) (653210 / 100000),
      ∃ A₀ ∈ Set.Ioo (428997 / 100000 : ℝ) (429017 / 100000),
        jumpFn A₀ benchmarkGamma benchmarkZeta benchmarkF F₀ = 0 ∧
          deriv (fun a ↦ jumpFn a benchmarkGamma benchmarkZeta benchmarkF F₀) A₀ = 0 ∧
          (benchmarkGamma, benchmarkZeta, benchmarkF, F₀) ∈ borderSet := by
  refine certify_upper_F0 (m := 429007 / 100000) (δa := 1 / 10000)
    (b₁ := 653209 / 100000) (b₂ := 653210 / 100000) (cb := 1306419 / 200000) (δb := 1 / 200000) ?_
  simp only [jumpFn_eq_factored, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    jumpPolyF0, jumpPolyA0_eq_monomial, benchmarkGamma_def, benchmarkZeta_def, benchmarkF_def,
    map_add, hasseDeriv_monomial, eval_add, eval_monomial, cast_choose_eq, Nat.factorial]
  norm_num

/-- Existence of the positive border point `F ∈ (0.0269988, 0.0269991)` with multiple-root amplitude
`A₀ ∈ (1.7756, 1.7760)` at `(γ, ζ, F₀) = (0.0783, 0.025, 0.5)`. -/
theorem exists_borderPoint_F_2 :
    ∃ F ∈ Set.Ioo (269988 / 10000000 : ℝ) (269991 / 10000000),
      ∃ A₀ ∈ Set.Ioo (17756 / 10000 : ℝ) (17760 / 10000),
        jumpFn A₀ benchmarkGamma benchmarkZeta F (1 / 2) = 0 ∧
          deriv (fun a ↦ jumpFn a benchmarkGamma benchmarkZeta F (1 / 2)) A₀ = 0 ∧
          (benchmarkGamma, benchmarkZeta, F, (1 / 2 : ℝ)) ∈ borderSet := by
  refine certify_lower_F (m := 17758 / 10000) (δa := 2 / 10000) (b₁ := 269988 / 10000000)
    (b₂ := 269990 / 10000000) (cb := 269989 / 10000000) (δb := 1 / 10000000) ?_
  simp only [jumpFn_eq_factored, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    jumpPolyF, jumpPolyA0_eq_monomial, benchmarkGamma_def, benchmarkZeta_def,
    map_add, hasseDeriv_monomial, eval_add, eval_monomial, cast_choose_eq, Nat.factorial]
  norm_num

/-- Existence of the positive border point `F ∈ (0.077924, 0.077928)` with multiple-root amplitude
`A₀ ∈ (0.7726, 0.7746)` at `(γ, ζ, F₀) = (0.0783, 0.025, 0.5)`. -/
theorem exists_borderPoint_F_3 :
    ∃ F ∈ Set.Ioo (77924 / 1000000 : ℝ) (77928 / 1000000),
      ∃ A₀ ∈ Set.Ioo (7726 / 10000 : ℝ) (7746 / 10000),
        jumpFn A₀ benchmarkGamma benchmarkZeta F (1 / 2) = 0 ∧
          deriv (fun a ↦ jumpFn a benchmarkGamma benchmarkZeta F (1 / 2)) A₀ = 0 ∧
          (benchmarkGamma, benchmarkZeta, F, (1 / 2 : ℝ)) ∈ borderSet := by
  refine certify_lower_F (m := 7736 / 10000) (δa := 1 / 1000) (b₁ := 77925 / 1000000)
    (b₂ := 77927 / 1000000) (cb := 77926 / 1000000) (δb := 1 / 1000000) ?_
  simp only [jumpFn_eq_factored, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    jumpPolyF, jumpPolyA0_eq_monomial, benchmarkGamma_def, benchmarkZeta_def,
    map_add, hasseDeriv_monomial, eval_add, eval_monomial, cast_choose_eq, Nat.factorial]
  norm_num

/-- Existence of the positive border point `F ∈ (0.5448595, 0.5448596)` with multiple-root
amplitude `A₀ ∈ (1.238335, 1.238345)` at `(γ, ζ, F₀) = (0.0783, 0.025, 0.5)`. -/
theorem exists_borderPoint_F_4 :
    ∃ F ∈ Set.Ioo (5448595 / 10000000 : ℝ) (5448596 / 10000000),
      ∃ A₀ ∈ Set.Ioo (1238335 / 1000000 : ℝ) (1238345 / 1000000),
        jumpFn A₀ benchmarkGamma benchmarkZeta F (1 / 2) = 0 ∧
          deriv (fun a ↦ jumpFn a benchmarkGamma benchmarkZeta F (1 / 2)) A₀ = 0 ∧
          (benchmarkGamma, benchmarkZeta, F, (1 / 2 : ℝ)) ∈ borderSet := by
  refine certify_upper_F (m := 123834 / 100000) (δa := 5 / 1000000)
    (b₁ := 54485950729 / 100000000000) (b₂ := 54485950731 / 100000000000)
    (cb := 5448595073 / 10000000000) (δb := 1 / 100000000000) ?_
  simp only [jumpFn_eq_factored, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    jumpPolyF, jumpPolyA0_eq_monomial, benchmarkGamma_def, benchmarkZeta_def,
    map_add, hasseDeriv_monomial, eval_add, eval_monomial, cast_choose_eq, Nat.factorial]
  norm_num

end Papers.arxiv_2203_05017
