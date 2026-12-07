module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Gao Chen, Yuchen Ding, "Quantitative
   results of the Romanov type representation functions", arXiv:2204.12287 (v4),
   https://arxiv.org/abs/2204.12287, DOI: https://doi.org/10.1093/qmath/haad022. Original paper
   copyright (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PrimeClusters.AdmissibleForms
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2204_12287.RepresentationDefs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2204_12287.RomanovBounds

/-!
# Quantitative Romanov Corollaries (1.3, 1.4) and Section 6 Consequences

This module formalizes Corollary 1.3, Corollary 1.4 (both positive-index $m \ge 1$ and
zero-included $m \ge 0$ forms), the asymptotic-density-zero vs. unboundedness Remark 1.2 following
Corollary 1.4, and the Section 6 conditional consequences of Conjecture 6.2
(`Nat.QuantitativeDicksonConjecture`) from Yong-Gao Chen and Yuchen Ding, *Quantitative results
of the Romanov type representation functions* (`arXiv:2204.12287v4`), inside
`Papers.arxiv_2204_12287.Romanov`.

## Main declarations

- `Papers.arxiv_2204_12287.Romanov.corollary_cor1a`: Corollary 1.3 giving constants
  $c, c' > 0$ depending only on $\alpha > 0$ with at least $x \exp(-c (\log x)^\alpha)$ integers
  $1 \le n \le x$ having $f_{\mathscr{A}}(n) \ge c' \log\log x$.
- `Papers.arxiv_2204_12287.Romanov.corollary_cor2`,
  `Papers.arxiv_2204_12287.Romanov.corollary_cor2_withZero`: Corollary 1.4 for
  $f_\ell(n)$ counting representations $n = p + 2^{m^\ell}$.
- `Papers.arxiv_2204_12287.Romanov.remark_cor2_density_zero_and_unbounded`: Remark 1.2 following
  Corollary 1.4 pairing asymptotic density zero for $\ell \ge 2$ with
  $\limsup_{n \to \infty} f_\ell(n) / \log\log n > 0$.
- `Papers.arxiv_2204_12287.Romanov.section6_conditional_addRepFun_limsup`,
  `Papers.arxiv_2204_12287.Romanov.section6_conditional_erdosRepFun_limsup`: Section 6
  conditional lower bounds under `Nat.QuantitativeDicksonConjecture` (Conjecture 6.2).

## Source correspondence

- `main.tex`:
  - Section 1, Corollary 1.3 (lines 252–259) and Section 4 proof (lines 968–988):
    `corollary_cor1a`.
  - Section 1, Corollary 1.4 (lines 261–269) and Section 4 proof (lines 993–998):
    `corollary_cor2`, `corollary_cor2_withZero`.
  - Section 1, Remark 1.2 after Corollary 1.4 (lines 271–278):
    `remark_cor2_density_zero_and_unbounded`.
  - Section 6, conditional bounds under Conjecture 6.2 (lines 1098–1100):
    `section6_conditional_addRepFun_limsup`, `section6_conditional_erdosRepFun_limsup`.

## Formalization Notes

- In `section6_conditional_addRepFun_limsup` (`main.tex` lines 1098–1099), we include the
  hypothesis `1 - δ < α` relating the growth exponent of $\mathscr{A}(m) > (\log m)^\alpha$ to
  the target exponent $1 - \delta$; because $f_{\mathscr{A}}(n) \le \mathscr{A}(n)$, any sequence
  with $\mathscr{A}(m) \asymp (\log m)^\alpha$ and $\alpha < 1 - \delta$ necessarily satisfies
  $\lim_{n \to \infty} f_{\mathscr{A}}(n) / (\log n)^{1 - \delta} = 0$.
-/

public section

namespace Papers.arxiv_2204_12287.Romanov

open Finset Real Filter

/-! ### 1. Analytic Growth Helpers -/

private lemma log_le_rpow_div_cor {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    Real.log u ≤ u ^ δ / δ := by
  have h1 : Real.log (u ^ δ) ≤ u ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu δ)
  rw [Real.log_rpow hu] at h1
  rw [le_div_iff₀ hδ]
  linarith

private lemma log_two_lt_one_cor : Real.log 2 < 1 := by
  have h_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h_two : (2 : ℝ) < Real.exp 1 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith
  simpa [Real.log_exp] using Real.log_lt_log zero_lt_two h_two

private lemma exists_gap_dominate_log_log_log {c₁ α₁ : ℝ} (hc₁ : 0 < c₁) (hα₁0 : 0 < α₁)
    (hα₁_lt1 : α₁ < 1) :
    ∃ X_gap : ℝ, Real.exp (Real.exp 2) ≤ X_gap ∧ ∀ X : ℝ, X_gap ≤ X →
      Real.log 2 + (1 / α₁) * Real.log (Real.log (Real.log X)) ≤
        c₁ * (1 - α₁ ^ α₁) * (Real.log X) ^ α₁ := by
  have hα₁_pow_lt1 : α₁ ^ α₁ < 1 := Real.rpow_lt_one hα₁0.le hα₁_lt1 hα₁0
  have hgap_pos : 0 < c₁ * (1 - α₁ ^ α₁) := mul_pos hc₁ (sub_pos.mpr hα₁_pow_lt1)
  let δ : ℝ := α₁ / 2
  have hδ : 0 < δ := by positivity
  let B₁ : ℝ :=
    max (Real.exp 2) (((Real.log 2 + 1 / (α₁ * δ)) / (c₁ * (1 - α₁ ^ α₁))) ^ (1 / δ))
  refine ⟨Real.exp B₁, Real.exp_le_exp.mpr (le_max_left _ _), fun X hX ↦ ?_⟩
  have hB₁_le : B₁ ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
  have hlogX_e2 : Real.exp 2 ≤ Real.log X := (le_max_left _ _).trans hB₁_le
  have hlogX_gt1 : 1 < Real.log X := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hlogX_pos : 0 < Real.log X := lt_trans zero_lt_one hlogX_gt1
  have hloglogX_pos : 0 < Real.log (Real.log X) := by
    have h1 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h2 := Real.log_le_log (by norm_num) (h1.trans hlogX_e2)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith
  have hlog3_le : Real.log (Real.log (Real.log X)) ≤ (Real.log X) ^ δ / δ := by
    have h1 : Real.log (Real.log (Real.log X)) ≤ Real.log (Real.log X) :=
      (Real.log_le_sub_one_of_pos hloglogX_pos).trans (by linarith)
    have h2 : Real.log (Real.log X) ≤ (Real.log X) ^ δ / δ :=
      log_le_rpow_div_cor hδ hlogX_pos
    exact h1.trans h2
  have hone_le_rpow : 1 ≤ (Real.log X) ^ δ := Real.one_le_rpow hlogX_gt1.le hδ.le
  have hconst_le : Real.log 2 + 1 / (α₁ * δ) ≤ c₁ * (1 - α₁ ^ α₁) * (Real.log X) ^ δ := by
    have hbase :
        ((Real.log 2 + 1 / (α₁ * δ)) / (c₁ * (1 - α₁ ^ α₁))) ^ (1 / δ) ≤ Real.log X :=
      (le_max_right _ _).trans hB₁_le
    have hnn : 0 ≤ (Real.log 2 + 1 / (α₁ * δ)) / (c₁ * (1 - α₁ ^ α₁)) := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      positivity
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hbase hδ.le
    rw [← Real.rpow_mul hnn, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
    exact ((div_le_iff₀ hgap_pos).mp h).trans_eq (mul_comm _ _)
  have hsq : (Real.log X) ^ δ * (Real.log X) ^ δ = (Real.log X) ^ α₁ := by
    rw [← Real.rpow_add hlogX_pos]
    congr 1; dsimp [δ]; ring
  calc Real.log 2 + (1 / α₁) * Real.log (Real.log (Real.log X))
      ≤ Real.log 2 * (Real.log X) ^ δ + (1 / α₁) * ((Real.log X) ^ δ / δ) := by
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
        exact add_le_add (le_mul_of_one_le_right hlog2_nn hone_le_rpow)
          (mul_le_mul_of_nonneg_left hlog3_le (by positivity))
    _ = (Real.log 2 + 1 / (α₁ * δ)) * (Real.log X) ^ δ := by
        field_simp [hα₁0.ne', hδ.ne']
    _ ≤ (c₁ * (1 - α₁ ^ α₁) * (Real.log X) ^ δ) * (Real.log X) ^ δ :=
        mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hlogX_pos.le δ)
    _ = c₁ * (1 - α₁ ^ α₁) * (Real.log X) ^ α₁ := by rw [mul_assoc, hsq]

/-! ### 2. Corollaries 1.3 and 1.4 and Remark -/

/-- **Corollary 1.3** (`main.tex` lines 252–259, proof lines 968–988): for every
$\alpha > 0$, there exist constants $c, c' > 0$ depending only on $\alpha$ such that for any
strictly increasing sequence $a_1 < a_2 < \dots$ of positive integers satisfying
$\mathscr{A}(x) > (\log x)^\alpha$ for all sufficiently large $x$, and every sufficiently large
$x$, there are at least $x \exp(-c (\log x)^\alpha)$ integers $1 \le n \le x$ with
$f_{\mathscr{A}}(n) \ge c' \log\log x$. -/
theorem corollary_cor1a {α : ℝ} (hα : 0 < α) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ {a : ℕ → ℕ}, StrictMono a → (∀ i : ℕ, 1 ≤ a i) →
        (∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ α < (seqCount a x : ℝ)) →
        ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          x * Real.exp (-c * (Real.log x) ^ α) ≤
            (((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦
              c' * Real.log (Real.log x) ≤ (addRepFun a n : ℝ)).card : ℝ) := by
  let α₁ : ℝ := min α (1 / 5)
  have hα₁0 : 0 < α₁ := lt_min hα (by norm_num)
  have hα₁4 : α₁ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hα₁_le : α₁ ≤ α := min_le_left _ _
  have hα₁_lt1 : α₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨c₁, c'₁, x₁, hc₁, hc'₁, hx₁_e2, hthm⟩ := theorem_1_seq hα₁0 hα₁4
  let c : ℝ := c₁
  let c' : ℝ := c'₁ / 2
  have hc : 0 < c := hc₁
  have hc' : 0 < c' := by positivity
  obtain ⟨X_gap, hX_gap_e2, hgap⟩ := exists_gap_dominate_log_log_log hc₁ hα₁0 hα₁_lt1
  refine ⟨c, c', hc, hc', fun {a} ha ha_pos hA ↦ ?_⟩
  obtain ⟨X_A, hX_A⟩ := Filter.eventually_atTop.mp hA
  let X_min : ℝ := max (max x₁ X_gap) (max X_A (Real.exp (Real.exp (2 * Real.log 2))))
  have hX_min_e2 : Real.exp (Real.exp 2) ≤ X_min :=
    hx₁_e2.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hX_min_pos : 0 < X_min := lt_of_lt_of_le (Real.exp_pos _) hX_min_e2
  have hX_min_ll_ge2 : 2 ≤ Real.log (Real.log X_min) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hX_min_e2; rw [Real.log_exp] at hlog
    have h2 := Real.log_le_log (Real.exp_pos 2) hlog; rwa [Real.log_exp] at h2
  let x₀ : ℝ := max (max 4 (Real.exp 1)) (2 * (X_min * Real.log (Real.log X_min)) ^ (1 / α₁))
  have hx₀_ge2 : 2 ≤ x₀ :=
    (by norm_num : (2 : ℝ) ≤ 4).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨x₀, hx₀_ge2, fun x hx ↦ ?_⟩
  have hx_ge4 : 4 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_e1 : Real.exp 1 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_prod : 2 * (X_min * Real.log (Real.log X_min)) ^ (1 / α₁) ≤ x :=
    (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hhalf_x_pos : 0 < x / 2 := by linarith
  have h_target_ge : X_min * Real.log (Real.log X_min) ≤ (x / 2) ^ α₁ := by
    have hdiv : (X_min * Real.log (Real.log X_min)) ^ (1 / α₁) ≤ x / 2 := by linarith
    have hnn : 0 ≤ X_min * Real.log (Real.log X_min) := by positivity
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hdiv hα₁0.le
    rwa [← Real.rpow_mul hnn, one_div_mul_cancel hα₁0.ne', Real.rpow_one] at h
  let g : ℝ → ℝ := fun t ↦ t * Real.log (Real.log t)
  let U : ℝ := (x / 2) ^ α₁ + 1
  have hXU : X_min ≤ U := by
    have h1 : X_min ≤ X_min * Real.log (Real.log X_min) :=
      le_mul_of_one_le_right hX_min_pos.le (by linarith only [hX_min_ll_ge2])
    linarith only [h1, h_target_ge]
  have hU_e2 : Real.exp (Real.exp 2) ≤ U := hX_min_e2.trans hXU
  have hU_ll : 2 ≤ Real.log (Real.log U) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hU_e2; rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos 2) h1; rwa [Real.log_exp] at h2
  have hgU : (x / 2) ^ α₁ ≤ g U := by
    dsimp [g, U]
    have h1 : (x / 2) ^ α₁ + 1 ≤ ((x / 2) ^ α₁ + 1) * 2 := by
      have : 0 ≤ (x / 2) ^ α₁ := Real.rpow_nonneg hhalf_x_pos.le _
      linarith
    exact (by linarith : (x / 2) ^ α₁ ≤ (x / 2) ^ α₁ + 1).trans
      (h1.trans (mul_le_mul_of_nonneg_left hU_ll (by positivity)))
  have hg_cont : ContinuousOn g (Set.Icc X_min U) := by
    refine continuousOn_id.mul
      (ContinuousOn.log (ContinuousOn.log continuousOn_id fun t ht ↦ ?_) fun t ht ↦ ?_)
    · exact (lt_of_lt_of_le (Real.exp_pos _) (hX_min_e2.trans ht.1)).ne'
    · have ht_e2 : Real.exp (Real.exp 2) ≤ t := hX_min_e2.trans ht.1
      have hlogt : Real.exp 2 ≤ Real.log t := by
        have := Real.log_le_log (Real.exp_pos _) ht_e2; rwa [Real.log_exp] at this
      exact (lt_of_lt_of_le (Real.exp_pos 2) hlogt).ne'
  obtain ⟨X, hX_mem, hXg⟩ :=
    intermediate_value_Icc hXU hg_cont ⟨h_target_ge, hgU⟩
  have hX_min_le : X_min ≤ X := hX_mem.1
  have hX_x₁ : x₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX_min_le
  have hX_gap : X_gap ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX_min_le
  have hX_XA : X_A ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX_min_le
  have hX_e2log2 : Real.exp (Real.exp (2 * Real.log 2)) ≤ X :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hX_min_le
  have hX_e2 : Real.exp (Real.exp 2) ≤ X := hX_gap_e2.trans hX_gap
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX_e2
  have hlogX_gt1 : 1 < Real.log X := by
    have h1 : Real.exp 2 ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos _) hX_e2; rwa [Real.log_exp] at this
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hloglogX_ge2 : 2 ≤ Real.log (Real.log X) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hX_e2; rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos 2) h1; rwa [Real.log_exp] at h2
  have hseq_X : (Real.log X) ^ α₁ < (seqCount a X : ℝ) :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hlogX_gt1.le hα₁_le) (hX_A X hX_XA)
  have hℓ_one : ∀ i : ℕ, i < seqCount a X →
      1 ≤ (1 : ℕ) ∧ ((1 : ℕ) : ℝ) < 0.9 * Real.log (Real.log X) ∧ Nat.Coprime 1 (a i) :=
    fun i _ ↦ ⟨le_rfl, by push_cast; linarith, Nat.coprime_one_left (a i)⟩
  have hres := hthm hX_x₁ hseq_X ha ha_pos hℓ_one
  have hXg_eq : X * Real.log (Real.log X) = (x / 2) ^ α₁ := hXg
  have hhalf_eq : (X * Real.log (Real.log X)) ^ (1 / α₁) = x / 2 := by
    rw [hXg_eq, ← Real.rpow_mul hhalf_x_pos.le, mul_one_div_cancel hα₁0.ne', Real.rpow_one]
  have h2half_eq : 2 * (X * Real.log (Real.log X)) ^ (1 / α₁) = x := by rw [hhalf_eq]; ring
  have hX_pow_eq : X ^ (1 / α₁) = (x / 2) / (Real.log (Real.log X)) ^ (1 / α₁) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos (by linarith) _).ne',
      ← Real.mul_rpow hX_pos.le (by linarith : 0 ≤ Real.log (Real.log X)), hhalf_eq]
  have hX_le_x_pow : X ≤ x ^ α₁ := by
    have h1 : X ≤ X * Real.log (Real.log X) :=
      le_mul_of_one_le_right hX_pos.le (by linarith only [hloglogX_ge2])
    have h2 : (x / 2) ^ α₁ ≤ x ^ α₁ :=
      Real.rpow_le_rpow hhalf_x_pos.le (by linarith only [hx_pos]) hα₁0.le
    exact h1.trans (hXg_eq.trans_le h2)
  have hlogX_le : Real.log X ≤ α₁ * Real.log x := by
    have h := Real.log_le_log hX_pos hX_le_x_pow
    rwa [Real.log_rpow hx_pos] at h
  have hlogX_pow_le : (Real.log X) ^ α₁ ≤ α₁ ^ α₁ * (Real.log x) ^ α₁ := by
    have h := Real.rpow_le_rpow (by linarith only [hlogX_gt1]) hlogX_le hα₁0.le
    rwa [Real.mul_rpow hα₁0.le (Real.log_pos (by linarith only [hx_ge4] : 1 < x)).le] at h
  have hexp_diff : 2 * (Real.log (Real.log X)) ^ (1 / α₁) ≤
      Real.exp (c₁ * ((Real.log x) ^ α₁ - (Real.log X) ^ α₁)) := by
    have hlogx_gt_logX : (Real.log X) ^ α₁ ≤ (Real.log x) ^ α₁ := by
      have h_pow_le : x ^ α₁ ≤ x := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ge4]) hα₁_lt1.le
      exact Real.rpow_le_rpow (by linarith only [hlogX_gt1])
        (Real.log_le_log hX_pos (hX_le_x_pow.trans h_pow_le)) hα₁0.le
    have h_gap_x : c₁ * (1 - α₁ ^ α₁) * (Real.log X) ^ α₁ ≤
        c₁ * ((Real.log x) ^ α₁ - (Real.log X) ^ α₁) := by
      have hsub_nn : 0 ≤ 1 - α₁ ^ α₁ :=
        sub_nonneg.mpr (Real.rpow_lt_one hα₁0.le hα₁_lt1 hα₁0).le
      have h1 : (1 - α₁ ^ α₁) * (Real.log X) ^ α₁ ≤ (1 - α₁ ^ α₁) * (Real.log x) ^ α₁ :=
        mul_le_mul_of_nonneg_left hlogx_gt_logX hsub_nn
      have h2 : (1 - α₁ ^ α₁) * (Real.log x) ^ α₁ ≤ (Real.log x) ^ α₁ - (Real.log X) ^ α₁ := by
        linarith only [hlogX_pow_le]
      calc c₁ * (1 - α₁ ^ α₁) * (Real.log X) ^ α₁
          = c₁ * ((1 - α₁ ^ α₁) * (Real.log X) ^ α₁) := by ring
        _ ≤ c₁ * ((Real.log x) ^ α₁ - (Real.log X) ^ α₁) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hc₁.le
    have hlog_lhs : Real.log (2 * (Real.log (Real.log X)) ^ (1 / α₁)) ≤
        c₁ * ((Real.log x) ^ α₁ - (Real.log X) ^ α₁) := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by linarith) _).ne',
        Real.log_rpow (by linarith)]
      exact (hgap X hX_gap).trans h_gap_x
    calc 2 * (Real.log (Real.log X)) ^ (1 / α₁)
        = Real.exp (Real.log (2 * (Real.log (Real.log X)) ^ (1 / α₁))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (c₁ * ((Real.log x) ^ α₁ - (Real.log X) ^ α₁)) := Real.exp_le_exp.mpr hlog_lhs
  have hLHS_le : x * Real.exp (-c * (Real.log x) ^ α) ≤
      X ^ (1 / α₁) * Real.exp (-c₁ * (Real.log X) ^ α₁) := by
    have hlogx_ge1 : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) hx_e1; rwa [Real.log_exp] at this
    have hexp_α : Real.exp (-c * (Real.log x) ^ α) ≤ Real.exp (-c₁ * (Real.log x) ^ α₁) := by
      refine Real.exp_le_exp.mpr ?_
      have hpow := Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hα₁_le
      dsimp [c]; nlinarith
    have hdiv_le : x / Real.exp (c₁ * ((Real.log x) ^ α₁ - (Real.log X) ^ α₁)) ≤ X ^ (1 / α₁) := by
      rw [hX_pow_eq, div_le_div_iff₀ (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) _)]
      calc x * (Real.log (Real.log X)) ^ (1 / α₁)
          = (x / 2) * (2 * (Real.log (Real.log X)) ^ (1 / α₁)) := by ring
        _ ≤ (x / 2) * Real.exp (c₁ * ((Real.log x) ^ α₁ - (Real.log X) ^ α₁)) :=
            mul_le_mul_of_nonneg_left hexp_diff hhalf_x_pos.le
    calc x * Real.exp (-c * (Real.log x) ^ α)
        ≤ x * Real.exp (-c₁ * (Real.log x) ^ α₁) :=
          mul_le_mul_of_nonneg_left hexp_α hx_pos.le
      _ = (x / Real.exp (c₁ * ((Real.log x) ^ α₁ - (Real.log X) ^ α₁))) *
            Real.exp (-c₁ * (Real.log X) ^ α₁) := by
          rw [div_mul_eq_mul_div, eq_div_iff (Real.exp_pos _).ne', mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ X ^ (1 / α₁) * Real.exp (-c₁ * (Real.log X) ^ α₁) :=
          mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le
  have hloglog_half : (1 / 2 : ℝ) * Real.log (Real.log x) ≤ Real.log (Real.log (x / 2)) := by
    have hlogx2_pos : 0 < Real.log (x / 2) := Real.log_pos (by linarith only [hx_ge4])
    have hx_half_ge : X ≤ x / 2 := by
      have hX_le_prod : X ≤ X * Real.log (Real.log X) :=
        le_mul_of_one_le_right hX_pos.le (by linarith only [hloglogX_ge2])
      have h_prod_le_half : X * Real.log (Real.log X) ≤ x / 2 := by
        rw [hXg_eq]
        have hx2_ge1 : 1 ≤ x / 2 := by linarith only [hx_ge4]
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx2_ge1 hα₁_lt1.le
      exact hX_le_prod.trans h_prod_le_half
    have hlog_x2_ge : Real.exp (2 * Real.log 2) ≤ Real.log (x / 2) := by
      have h1 := Real.log_le_log (Real.exp_pos _) (hX_e2log2.trans hx_half_ge)
      rwa [Real.log_exp] at h1
    have hloglog_x2_ge : 2 * Real.log 2 ≤ Real.log (Real.log (x / 2)) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hlog_x2_ge
      rwa [Real.log_exp] at h1
    have hlog_x_le : Real.log x ≤ 2 * Real.log (x / 2) := by
      have hx_eq : x = 2 * (x / 2) := by ring
      conv_lhs => rw [hx_eq, Real.log_mul (by norm_num) hhalf_x_pos.ne']
      have h2_le_x2 : (2 : ℝ) ≤ x / 2 := by linarith only [hx_ge4]
      have hlog_le := Real.log_le_log zero_lt_two h2_le_x2
      linarith only [hlog_le]
    have hloglog_x_le : Real.log (Real.log x) ≤ Real.log 2 + Real.log (Real.log (x / 2)) := by
      have h1 := Real.log_le_log (Real.log_pos (by linarith only [hx_ge4])) hlog_x_le
      rwa [Real.log_mul (by norm_num) hlogx2_pos.ne'] at h1
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith only [hloglog_x_le, hloglog_x2_ge, hlog2_nn]
  refine hLHS_le.trans (hres.trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_)))
  rw [h2half_eq, hhalf_eq] at hn
  rw [Finset.mem_filter, Finset.mem_Ico] at hn
  have hn_lo : x / 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn.1.1
  have hn_hi : (n : ℝ) < x := Nat.lt_ceil.mp hn.1.2
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hn_fl : n ≤ ⌊x⌋₊ := Nat.le_floor hn_hi.le
  have hloglogn_ge : Real.log (Real.log (x / 2)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (Real.log_pos (by linarith))
      (Real.log_le_log hhalf_x_pos hn_lo)
  have hcnt_ge : c' * Real.log (Real.log x) ≤ (addRepFun a n : ℝ) := by
    have h_ext : extRepFun a (fun _ ↦ 1) n = addRepFun a n := extRepFun_const_one a n
    rw [← h_ext]
    calc c' * Real.log (Real.log x)
        = c'₁ * ((1 / 2 : ℝ) * Real.log (Real.log x)) := by dsimp [c']; ring
      _ ≤ c'₁ * Real.log (Real.log (x / 2)) := mul_le_mul_of_nonneg_left hloglog_half hc'₁.le
      _ ≤ c'₁ * Real.log (Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hloglogn_ge hc'₁.le
      _ ≤ (extRepFun a (fun _ ↦ 1) n : ℝ) := hn.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn_fl⟩, hcnt_ge⟩

private lemma seqCount_powTwo_pow_eventually_gt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (Real.log x) ^ (1 / (ℓ : ℝ)) < (seqCount (fun i : ℕ ↦ 2 ^ ((i + 1) ^ ℓ)) x : ℝ) := by
  let a : ℕ → ℕ := fun i ↦ 2 ^ ((i + 1) ^ ℓ)
  have ha : StrictMono a := fun i j hij ↦
    Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_left (Nat.add_lt_add_right hij 1) (by omega))
  have ha_pos : ∀ i : ℕ, 1 ≤ a i := fun _ ↦ Nat.one_le_two_pow
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hα : (0 : ℝ) < 1 / (ℓ : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcoef_gt1 : 1 < (1 / Real.log 2) ^ (1 / (ℓ : ℝ)) :=
    Real.one_lt_rpow ((one_lt_div hlog2_pos).mpr log_two_lt_one_cor) hα
  let B : ℝ := 1 / ((1 / Real.log 2) ^ (1 / (ℓ : ℝ)) - 1) + 1
  refine Filter.eventually_atTop.mpr ⟨Real.exp (B ^ ℓ) + 2, fun x hx ↦ ?_⟩
  have hx_gt2 : 2 < x := by
    have : 0 < Real.exp (B ^ ℓ) := Real.exp_pos _
    linarith only [hx, this]
  have hx_pos : 0 < x := by linarith only [hx_gt2]
  have hx_exp : Real.exp (B ^ ℓ) ≤ x := by linarith only [hx]
  have hB_pow_le : B ^ ℓ ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_exp; rwa [Real.log_exp] at this
  have hB_pos : 0 < B := by
    have : 0 < (1 / Real.log 2) ^ (1 / (ℓ : ℝ)) - 1 := sub_pos.mpr hcoef_gt1
    dsimp [B]; positivity
  have hB_le_rpow : B ≤ (Real.log x) ^ (1 / (ℓ : ℝ)) := by
    have h := Real.rpow_le_rpow (pow_nonneg hB_pos.le ℓ) hB_pow_le hα.le
    rwa [← Real.rpow_natCast B ℓ, ← Real.rpow_mul hB_pos.le,
      mul_one_div_cancel hℓ_pos.ne', Real.rpow_one] at h
  let u : ℝ := (Real.log x / Real.log 2) ^ (1 / (ℓ : ℝ))
  have hu_nn : 0 ≤ u :=
    Real.rpow_nonneg (div_nonneg (Real.log_nonneg (by linarith only [hx_gt2])) hlog2_pos.le) _
  have h_diff_gt1 :
      1 < ((1 / Real.log 2) ^ (1 / (ℓ : ℝ)) - 1) * (Real.log x) ^ (1 / (ℓ : ℝ)) := by
    have h1 : 1 < ((1 / Real.log 2) ^ (1 / (ℓ : ℝ)) - 1) * B := by
      dsimp [B]
      have hd : 0 < (1 / Real.log 2) ^ (1 / (ℓ : ℝ)) - 1 := sub_pos.mpr hcoef_gt1
      rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one]
      linarith
    exact h1.trans_le (mul_le_mul_of_nonneg_left hB_le_rpow (sub_pos.mpr hcoef_gt1).le)
  have hu_eq : u = (1 / Real.log 2) ^ (1 / (ℓ : ℝ)) * (Real.log x) ^ (1 / (ℓ : ℝ)) := by
    dsimp [u]
    rw [div_eq_mul_inv,
      Real.mul_rpow (Real.log_nonneg (by linarith only [hx_gt2])) (inv_nonneg.mpr hlog2_pos.le),
      ← one_div (Real.log 2), mul_comm]
  have hfl_gt : (Real.log x) ^ (1 / (ℓ : ℝ)) < (⌊u⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one u
    linarith
  have hfl_le_seq : ⌊u⌋₊ ≤ seqCount a x := by
    by_cases hfl0 : ⌊u⌋₊ = 0
    · simp [hfl0]
    · have hlt : ⌊u⌋₊ - 1 < seqCount a x := by
        rw [lt_seqCount_iff ha ha_pos (by linarith only [hx_pos])]
        change ((2 ^ ((⌊u⌋₊ - 1 + 1) ^ ℓ) : ℕ) : ℝ) ≤ x
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hfl0)]
        have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nn
        have hpow : ((⌊u⌋₊ : ℝ) ^ ℓ) ≤ u ^ ℓ :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 ℓ
        have hu_pow : u ^ ℓ = Real.log x / Real.log 2 := by
          have hlog_div_nn : 0 ≤ Real.log x / Real.log 2 :=
            div_nonneg (Real.log_nonneg (by linarith only [hx_gt2])) hlog2_pos.le
          dsimp [u]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_div_nn,
            one_div_mul_cancel hℓ_pos.ne', Real.rpow_one]
        have hlog_le : ((⌊u⌋₊ ^ ℓ : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
          push_cast
          exact (mul_le_mul_of_nonneg_right (hpow.trans_eq hu_pow) hlog2_pos.le).trans_eq
            (div_mul_cancel₀ _ hlog2_pos.ne')
        calc ((2 ^ (⌊u⌋₊ ^ ℓ) : ℕ) : ℝ)
            = Real.exp (Real.log (((2 ^ (⌊u⌋₊ ^ ℓ) : ℕ) : ℝ))) :=
              (Real.exp_log (by positivity)).symm
          _ = Real.exp (((⌊u⌋₊ ^ ℓ : ℕ) : ℝ) * Real.log 2) := by
              congr 1
              rw [show (((2 ^ (⌊u⌋₊ ^ ℓ) : ℕ) : ℝ)) = (2 : ℝ) ^ (⌊u⌋₊ ^ ℓ) by push_cast; rfl,
                Real.log_pow]
          _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hlog_le
          _ = x := Real.exp_log hx_pos
      omega
  exact hfl_gt.trans_le (Nat.cast_le.mpr hfl_le_seq)

/-- **Corollary 1.4** (`main.tex` lines 261–269, proof lines 993–998): for every integer
$\ell \ge 1$, there exist positive constants $c, c' > 0$ depending only on $\ell$ such that for all
sufficiently large $x$, there are at least $x \exp(-c (\log x)^{1/\ell})$ integers $1 \le n \le x$
with $f_\ell(n) \ge c' \log\log x$, where $f_\ell(n) = \mathrm{powerTwoRepFun}\,\ell\,n$ counts
solutions $n = p + 2^{m^\ell}$ ($p$ prime, $m \ge 1$). -/
theorem corollary_cor2 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ c c' x₀ : ℝ, 0 < c ∧ 0 < c' ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      x * Real.exp (-c * (Real.log x) ^ (1 / (ℓ : ℝ))) ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦
          c' * Real.log (Real.log x) ≤ (powerTwoRepFun ℓ n : ℝ)).card : ℝ) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hα : (0 : ℝ) < 1 / (ℓ : ℝ) := by positivity
  obtain ⟨c, c', hc, hc', hcor⟩ := corollary_cor1a hα
  let a : ℕ → ℕ := fun i ↦ 2 ^ ((i + 1) ^ ℓ)
  have ha : StrictMono a := fun i j hij ↦
    Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_left (Nat.add_lt_add_right hij 1) (by omega))
  have ha_pos : ∀ i : ℕ, 1 ≤ a i := fun _ ↦ Nat.one_le_two_pow
  obtain ⟨x₀, hx₀_ge2, hx₀⟩ := hcor ha ha_pos (seqCount_powTwo_pow_eventually_gt hℓ)
  refine ⟨c, c', x₀, hc, hc', hx₀_ge2, fun x hx ↦ ?_⟩
  refine (hx₀ x hx).trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_))
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.trans_eq (congrArg Nat.cast (powerTwoRepFun_eq_addRepFun hℓ n).symm)⟩

/-- Zero-included (`m ≥ 0`) version of `corollary_cor2` for `powerTwoRepFunWithZero ℓ n`. -/
theorem corollary_cor2_withZero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ c c' x₀ : ℝ, 0 < c ∧ 0 < c' ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      x * Real.exp (-c * (Real.log x) ^ (1 / (ℓ : ℝ))) ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦
          c' * Real.log (Real.log x) ≤ (powerTwoRepFunWithZero ℓ n : ℝ)).card : ℝ) := by
  obtain ⟨c, c', x₀, hc, hc', hx₀_ge2, hcor⟩ := corollary_cor2 hℓ
  refine ⟨c, c', x₀, hc, hc', hx₀_ge2, fun x hx ↦ (hcor x hx).trans (Nat.cast_le.mpr ?_)⟩
  refine Finset.card_le_card fun n hn ↦ ?_
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.trans (Nat.cast_le.mpr (powerTwoRepFun_le_powerTwoRepFunWithZero ℓ n))⟩

/-- **Remark after Corollary 1.4** (`main.tex` lines 271–278): for every $\ell \ge 2$,
the set $\{n \in \mathbb{N} : f_\ell(n) \ge 1\}$ has asymptotic density zero (with upper bound
$O_\ell(x / (\log x)^{1 - 1/\ell})$), yet $\limsup_{n \to \infty} f_\ell(n) / \log\log n > 0$. -/
theorem remark_cor2_density_zero_and_unbounded {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ 0 < powerTwoRepFun ℓ n)).card : ℝ) ≤
        C * (x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ)))) ∧
    Filter.Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ 0 < powerTwoRepFun ℓ n)).card : ℝ) / x)
      Filter.atTop (nhds 0) ∧
    (∃ c' > 0, ∃ᶠ n : ℕ in Filter.atTop,
      c' * Real.log (Real.log (n : ℝ)) ≤ (powerTwoRepFun ℓ n : ℝ)) ∧
    (0 : EReal) < Filter.limsup
      (fun n : ℕ ↦ (((powerTwoRepFun ℓ n : ℝ) / Real.log (Real.log (n : ℝ))) : EReal))
      Filter.atTop := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hα : (0 : ℝ) < 1 / (ℓ : ℝ) := by positivity
  let a : ℕ → ℕ := fun i ↦ 2 ^ ((i + 1) ^ ℓ)
  let ℓ' : ℕ → ℕ := fun _ ↦ 1
  have ha : StrictMono a := fun i j hij ↦
    Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_left (Nat.add_lt_add_right hij 1) (by omega))
  have ha_pos : ∀ i : ℕ, 1 ≤ a i := fun _ ↦ Nat.one_le_two_pow
  have hA_inf : ∃ᶠ m : ℕ in Filter.atTop,
      (Real.log (m : ℝ)) ^ (1 / (ℓ : ℝ)) < (seqCount a (m : ℝ) : ℝ) := by
    have hev := (tendsto_natCast_atTop_atTop.eventually
      (seqCount_powTwo_pow_eventually_gt hℓ1)).frequently
    exact hev
  have hℓ_bound : ∀ᶠ m : ℕ in Filter.atTop, (ℓ' m : ℝ) < 0.9 * Real.log (Real.log (m : ℝ)) := by
    filter_upwards [Filter.eventually_gt_atTop ⌈Real.exp (Real.exp 2)⌉₊] with m hm
    have hm_e2 : Real.exp (Real.exp 2) < (m : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hm)
    have hlogm : Real.exp 2 < Real.log (m : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hm_e2; rwa [Real.log_exp] at this
    have hloglogm : 2 < Real.log (Real.log (m : ℝ)) := by
      have := Real.log_lt_log (Real.exp_pos 2) hlogm; rwa [Real.log_exp] at this
    dsimp [ℓ']; norm_num; linarith
  have hcor := corollary_cor1 hα ha ha_pos (fun _ ↦ le_rfl)
    (fun i ↦ Nat.coprime_one_left (a i)) hA_inf hℓ_bound
  have heq : ∀ n : ℕ, extRepFun a ℓ' n = powerTwoRepFun ℓ n := fun n ↦ by
    dsimp [a, ℓ']
    rw [extRepFun_const_one, ← powerTwoRepFun_eq_addRepFun hℓ1]
  have hcor' : (∃ c' > 0, ∃ᶠ n : ℕ in Filter.atTop,
      c' * Real.log (Real.log (n : ℝ)) ≤ (powerTwoRepFun ℓ n : ℝ)) ∧
    (0 : EReal) < Filter.limsup
      (fun n : ℕ ↦ (((powerTwoRepFun ℓ n : ℝ) / Real.log (Real.log (n : ℝ))) : EReal))
      Filter.atTop := by
    simp only [ℓ'] at heq
    simpa only [heq] using hcor
  exact ⟨exists_card_powerTwoRepFun_pos_le hℓ,
    tendsto_card_powerTwoRepFun_pos_div_zero hℓ, hcor'.1, hcor'.2⟩

/-! ### 3. Section 6 Conditional Consequences of Conjecture 6.2 -/

/-- **Section 6 conditional consequence for `addRepFun`** (`main.tex` lines 1098–1099):
assuming Conjecture 6.2 (`Nat.QuantitativeDicksonConjecture`), for any $0 < \delta < 1$
and any strictly increasing sequence $a_1 < a_2 < \dots$ of positive integers satisfying
$\mathscr{A}(m) > (\log m)^\alpha$ infinitely often for some $\alpha > 1 - \delta$, we have
$\limsup_{n \to \infty} f_{\mathscr{A}}(n) / (\log n)^{1 - \delta} > 0$. -/
theorem section6_conditional_addRepFun_limsup
    (hConj : Nat.QuantitativeDicksonConjecture) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {α : ℝ} (hα : 1 - δ < α) {a : ℕ → ℕ} (ha : StrictMono a) (ha_pos : ∀ i : ℕ, 1 ≤ a i)
    (hA_inf : ∃ᶠ m : ℕ in Filter.atTop, (Real.log (m : ℝ)) ^ α < (seqCount a (m : ℝ) : ℝ)) :
    (∃ c' > 0, ∃ᶠ n : ℕ in Filter.atTop,
      c' * (Real.log (n : ℝ)) ^ (1 - δ) ≤ (addRepFun a n : ℝ)) ∧
    (0 : EReal) < Filter.limsup
      (fun n : ℕ ↦ ((((addRepFun a n : ℝ) / (Real.log (n : ℝ)) ^ (1 - δ)) : ℝ) : EReal))
      Filter.atTop := by
  let θ : ℝ := (min α 1 + (1 - δ)) / 2
  let δ' : ℝ := 1 - θ
  have h1δ_lt_min : 1 - δ < min α 1 := lt_min hα (by linarith)
  have h1δ_lt_θ : 1 - δ < θ := by dsimp [θ]; linarith
  have hθ_lt_min : θ < min α 1 := by dsimp [θ]; linarith
  have hθ_lt_α : θ < α := hθ_lt_min.trans_le (min_le_left _ _)
  have hθ_lt1 : θ < 1 := hθ_lt_min.trans_le (min_le_right _ _)
  have hδ'_pos : 0 < δ' := by dsimp [δ']; linarith
  have hδ'_lt_δ : δ' < δ := by dsimp [δ']; linarith
  have h1δ'_eq : 1 - δ' = θ := by dsimp [δ']; ring
  have h1δ'_pos : 0 < 1 - δ' := by linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hgap_pos : 0 < δ - δ' := by linarith
  obtain ⟨c_CD, hc_CD, hCD⟩ := Int.exists_admissible_subfamily_of_coprime
  obtain ⟨x_conj, _, hConj_spec⟩ := hConj δ' hδ'_pos
  let c' : ℝ := (c_CD * (δ - δ')) / 4
  have hc' : 0 < c' := by positivity
  have h_succ : ∀ k : ℕ, k + 1 ≤ a k := fun k ↦ by
    induction k with
    | zero => exact ha_pos 0
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha (Nat.lt_succ_self k)))
  let K : ℝ := (1 + 1 / (1 - δ')) ^ (1 - δ')
  have hK_pos : 0 < K := by positivity
  let η : ℝ := α - (1 - δ')
  have hη_pos : 0 < η := by linarith
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop,
      c' * (Real.log (n : ℝ)) ^ (1 - δ) ≤ (addRepFun a n : ℝ) := by
    rw [Filter.frequently_atTop]
    intro N
    let M_min : ℕ :=
      max (max 16 (⌈(x_conj : ℝ) ^ (1 - δ')⌉₊ + 1))
        (max (⌈Real.exp (((N : ℝ) + 2) ^ (1 / α))⌉₊ + 1)
          (max (⌈Real.exp ((7 : ℝ) ^ (1 / (1 - δ')))⌉₊ + 1)
            (⌈Real.exp ((2 * (K + 1)) ^ (1 / η))⌉₊ + 1)))
    obtain ⟨m, hm_ge, hm_seq⟩ := (Filter.frequently_atTop.mp hA_inf) M_min
    have hm16 : 16 ≤ m :=
      (le_max_left _ _).trans ((le_max_left _ _).trans hm_ge)
    have hm_conj : ⌈(x_conj : ℝ) ^ (1 - δ')⌉₊ + 1 ≤ m :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hm_ge)
    have hm_N : ⌈Real.exp (((N : ℝ) + 2) ^ (1 / α))⌉₊ + 1 ≤ m :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hm_ge)
    have hm_7 : ⌈Real.exp ((7 : ℝ) ^ (1 / (1 - δ')))⌉₊ + 1 ≤ m :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm_ge))
    have hm_η : ⌈Real.exp ((2 * (K + 1)) ^ (1 / η))⌉₊ + 1 ≤ m :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm_ge))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := by
      have h16_e1 : Real.exp 1 ≤ (16 : ℝ) := by
        have h_neg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
          linarith only [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have h_inv : Real.exp (1 / 2) ≤ 2 := by
          have hmul := mul_le_mul_of_nonneg_right h_neg (Real.exp_pos (1 / 2)).le
          rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.exp_zero] at hmul
          linarith only [hmul]
        have h_e1 : Real.exp 1 ≤ 4 := by
          rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
          nlinarith only [h_inv, Real.exp_pos (1 / 2)]
        linarith only [h_e1]
      exact (by simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (h16_e1.trans (by exact_mod_cast hm16)))
    let X : ℕ := ⌈(m : ℝ) ^ (1 / (1 - δ'))⌉₊
    have hX_ge_rpow : (m : ℝ) ^ (1 / (1 - δ')) ≤ (X : ℝ) := Nat.le_ceil _
    have hm_le_X_rpow : (m : ℝ) ≤ (X : ℝ) ^ (1 - δ') := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le _) hX_ge_rpow h1δ'_pos.le
      rwa [← Real.rpow_mul hm_pos.le, one_div_mul_cancel h1δ'_pos.ne', Real.rpow_one] at h
    have hm_le_X : m ≤ X := by
      have h1 : (m : ℝ) ≤ (m : ℝ) ^ (1 / (1 - δ')) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm_gt1.le
          (show (1 : ℝ) ≤ 1 / (1 - δ') by
            rw [le_div_iff₀ h1δ'_pos]; linarith only [h1δ'_pos, hδ'_pos])
      exact_mod_cast h1.trans hX_ge_rpow
    have hX16 : 16 ≤ X := hm16.trans hm_le_X
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hX_ge_conj : x_conj ≤ X := by
      have h1 : (x_conj : ℝ) ^ (1 - δ') < (m : ℝ) :=
        (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (Nat.lt_of_succ_le hm_conj))
      have h2 : (x_conj : ℝ) ^ (1 - δ') < (X : ℝ) ^ (1 - δ') := h1.trans_le hm_le_X_rpow
      have h3 : (x_conj : ℝ) < (X : ℝ) := by
        by_contra hle
        push Not at hle
        exact h2.not_ge (Real.rpow_le_rpow hX_pos.le hle h1δ'_pos.le)
      exact_mod_cast h3.le
    let s : ℕ := ⌊(Real.log (X : ℝ)) ^ (1 - δ')⌋₊
    have hlogX_ge7 : (7 : ℝ) ^ (1 / (1 - δ')) ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp ((7 : ℝ) ^ (1 / (1 - δ'))) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_of_succ_le hm_7))
      have h2 := Real.log_le_log (Real.exp_pos _) (h1.trans (Nat.cast_le.mpr hm_le_X))
      rwa [Real.log_exp] at h2
    have h_rpowX_ge7 : (7 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 - δ') := by
      have h := Real.rpow_le_rpow (by positivity) hlogX_ge7 h1δ'_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1δ'_pos.ne', Real.rpow_one] at h
    have hs_ge6 : 6 ≤ s := by
      have := Nat.lt_floor_add_one ((Real.log (X : ℝ)) ^ (1 - δ'))
      exact_mod_cast (by linarith : (6 : ℝ) ≤ (s : ℝ))
    have hs_ge_half : (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (1 - δ') ≤ (s : ℝ) := by
      have := Nat.lt_floor_add_one ((Real.log (X : ℝ)) ^ (1 - δ'))
      linarith
    have hX_le_2rpow : (X : ℝ) ≤ 2 * (m : ℝ) ^ (1 / (1 - δ')) := by
      have h1 : (X : ℝ) < (m : ℝ) ^ (1 / (1 - δ')) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / (1 - δ')) :=
        Real.one_le_rpow hm_gt1.le (by positivity)
      linarith
    have hlogX_le_Km : Real.log (X : ℝ) ≤ (1 + 1 / (1 - δ')) * Real.log (m : ℝ) := by
      have h1 := Real.log_le_log hX_pos hX_le_2rpow
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hm_pos _).ne',
        Real.log_rpow hm_pos] at h1
      have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) := log_two_lt_one_cor.le.trans hlogm_ge1
      linarith
    have hrpowX_le : (Real.log (X : ℝ)) ^ (1 - δ') ≤ K * (Real.log (m : ℝ)) ^ (1 - δ') := by
      have h := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))
        hlogX_le_Km h1δ'_pos.le
      rw [Real.mul_rpow (by positivity) (by positivity)] at h
      exact h
    have hm_η_pow : 2 * (K + 1) ≤ (Real.log (m : ℝ)) ^ η := by
      have h1 : Real.exp ((2 * (K + 1)) ^ (1 / η)) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hm_η))
      have h2 : (2 * (K + 1)) ^ (1 / η) ≤ Real.log (m : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
      have h := Real.rpow_le_rpow (by positivity) h2 hη_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hη_pos.ne', Real.rpow_one] at h
    have hs_lt_seq : s + 1 < seqCount a (m : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ (1 - δ') :=
        Real.one_le_rpow hlogm_ge1 h1δ'_pos.le
      have h2 : (s : ℝ) + 1 ≤ (Real.log (X : ℝ)) ^ (1 - δ') + 1 := by
        linarith [Nat.floor_le (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (1 - δ'))]
      have h3 : K * (Real.log (m : ℝ)) ^ (1 - δ') + 1 ≤
          (K + 1) * (Real.log (m : ℝ)) ^ (1 - δ') := by
        linarith
      have h4 : (K + 1) * (Real.log (m : ℝ)) ^ (1 - δ') ≤
          (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ η * (Real.log (m : ℝ)) ^ (1 - δ') := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 : (Real.log (m : ℝ)) ^ η * (Real.log (m : ℝ)) ^ (1 - δ') =
          (Real.log (m : ℝ)) ^ α := by
        rw [← Real.rpow_add (by linarith)]; congr 1; dsimp [η]; ring
      have h6 : (s : ℝ) + 1 < (seqCount a (m : ℝ) : ℝ) := by
        calc (s : ℝ) + 1 ≤ (Real.log (X : ℝ)) ^ (1 - δ') + 1 := h2
          _ ≤ K * (Real.log (m : ℝ)) ^ (1 - δ') + 1 := by linarith
          _ ≤ (K + 1) * (Real.log (m : ℝ)) ^ (1 - δ') := h3
          _ ≤ (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ η * (Real.log (m : ℝ)) ^ (1 - δ') := h4
          _ = (1 / 2 : ℝ) * (Real.log (m : ℝ)) ^ α := by rw [mul_assoc, h5]
          _ < (Real.log (m : ℝ)) ^ α := by
              have : 0 < (Real.log (m : ℝ)) ^ α := by positivity
              linarith
          _ < (seqCount a (m : ℝ) : ℝ) := hm_seq
      exact_mod_cast h6
    let t : ℕ := seqCount a (m : ℝ)
    let t_last : ℕ := t - 1
    have ht_pos : 1 ≤ t := by omega
    have hs_le_t_last : s ≤ t_last := by omega
    have ha_t_last_le : a t_last ≤ m := (lt_seqCount_natCast_iff ha ha_pos).mp (by omega)
    let u_fin : Fin s → ℤ := fun _ ↦ 1
    let v_fin : Fin s → ℤ := fun i ↦ ((a t_last - a i.1 : ℕ) : ℤ)
    have hcop : ∀ i : Fin s, IsCoprime (u_fin i) (v_fin i) := fun _ ↦ isCoprime_one_left
    have hinj : Function.Injective (fun i : Fin s ↦ (u_fin i, v_fin i)) := fun i j hij ↦ by
      have hv_eq : ((a t_last - a i.1 : ℕ) : ℤ) = ((a t_last - a j.1 : ℕ) : ℤ) :=
        congrArg Prod.snd hij
      have hi_le : a i.1 ≤ a t_last := ha.monotone (by omega)
      have hj_le : a j.1 ≤ a t_last := ha.monotone (by omega)
      have ha_eq : a i.1 = a j.1 := by omega
      exact Fin.ext (ha.injective ha_eq)
    obtain ⟨k, emb, hk1, hk_lb, hadm⟩ :=
      hCD (by omega : 5 ≤ s) u_fin v_fin (fun _ ↦ le_rfl) hcop hinj
    let b : Fin k → ℕ := fun j ↦ a t_last - a (emb j).1
    have hb_inj : Function.Injective b := fun j₁ j₂ hEq ↦ by
      dsimp [b] at hEq
      have hj₁_le : a (emb j₁).1 ≤ a t_last := ha.monotone (by omega)
      have hj₂_le : a (emb j₂).1 ≤ a t_last := ha.monotone (by omega)
      have ha_eq : a (emb j₁).1 = a (emb j₂).1 := by omega
      exact emb.injective (Fin.ext (ha.injective ha_eq))
    have hb_adm : Nat.IsAdmissibleShifts k b :=
      Nat.isAdmissibleShifts_iff_isAdmissibleLinearForms.mpr hadm
    have hk_le_rpow : (k : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 - δ') := by
      have hk_le_s : k ≤ s := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective emb emb.injective
      exact (Nat.cast_le.mpr hk_le_s).trans
        (Nat.floor_le (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (1 - δ')))
    have hb_le_rpow : ∀ j : Fin k, (b j : ℝ) ≤ (X : ℝ) ^ (1 - δ') := fun j ↦ by
      have h1 : (b j : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.sub_le (a t_last) _).trans ha_t_last_le
      exact h1.trans hm_le_X_rpow
    obtain ⟨n, hn1, hnX, hn_prime⟩ :=
      hConj_spec X hX_ge_conj k b hb_inj hb_adm hk_le_rpow hb_le_rpow
    let n_out : ℕ := n + a t_last
    have hm_N_val : (N : ℝ) + 2 < (Real.log (m : ℝ)) ^ α := by
      have h1 : Real.exp (((N : ℝ) + 2) ^ (1 / α)) < (m : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast (Nat.lt_of_succ_le hm_N))
      have h2 : ((N : ℝ) + 2) ^ (1 / α) < Real.log (m : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
      have hα_pos : 0 < α := by linarith
      have h := Real.rpow_lt_rpow (by positivity) h2 hα_pos
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one] at h
    have hN_le_n_out : N ≤ n_out := by
      have hN_lt_t : (N : ℝ) + 2 < (t : ℝ) := hm_N_val.trans hm_seq
      have hN_nat : N + 1 ≤ t_last := by
        have : N + 2 ≤ t := by exact_mod_cast hN_lt_t.le
        omega
      have ha_ge : t_last + 1 ≤ a t_last := h_succ t_last
      dsimp [n_out]; omega
    have hadd_ge_k : k ≤ addRepFun a n_out := by
      rw [addRepFun_def]
      let f_idx : Fin k → ℕ := fun j ↦ (emb j).1
      have hf_inj : Function.Injective f_idx := fun j₁ j₂ h ↦ emb.injective (Fin.ext h)
      have hsub : Finset.univ.image f_idx ⊆
          (Finset.range (seqCount a (n_out : ℝ))).filter
            (fun i : ℕ ↦ a i ≤ n_out ∧ (n_out - a i).Prime) := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
        have hji_le : a (emb j).1 ≤ a t_last := ha.monotone (by omega)
        have ha_le_nout : a (emb j).1 ≤ n_out := hji_le.trans (Nat.le_add_left _ _)
        have hlt_seq : (emb j).1 < seqCount a (n_out : ℝ) :=
          (lt_seqCount_natCast_iff ha ha_pos).mpr ha_le_nout
        have hprime_sub : (n_out - a (emb j).1).Prime := by
          have heq : n_out - a (emb j).1 = n + b j := by dsimp [n_out, b]; omega
          rw [heq]
          exact hn_prime j
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_seq, ha_le_nout, hprime_sub⟩
      calc k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
        _ = (Finset.univ.image f_idx).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hn_out_le_2X : (n_out : ℝ) ≤ 2 * (X : ℝ) := by
      have hm_le_X' : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast hm_le_X
      have hn_le_X' : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnX
      have ha_le_m' : (a t_last : ℝ) ≤ (m : ℝ) := by exact_mod_cast ha_t_last_le
      dsimp [n_out]; push_cast; linarith
    have hn_out_pos : (0 : ℝ) < (n_out : ℝ) := by
      have : 1 ≤ n_out := by dsimp [n_out]; omega
      exact_mod_cast this
    have hlog_nout_le : Real.log (n_out : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have h1 := Real.log_le_log hn_out_pos hn_out_le_2X
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
      have h2X : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
      have hlog2 := Real.log_le_log zero_lt_two h2X
      linarith only [h1, hlog2]
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hloglogX_pos : 0 < Real.log (Real.log (X : ℝ)) := by
      have h1 : 1 < Real.log (X : ℝ) := by
        by_contra hle
        push Not at hle
        have hpow := Real.rpow_le_one hlogX_pos.le hle h1δ'_pos.le
        linarith only [hpow, h_rpowX_ge7]
      exact Real.log_pos h1
    have hlogs_le : Real.log (s : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have hs_le_rpow : (s : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 - δ') :=
        Nat.floor_le (by positivity)
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have h1 := Real.log_le_log hs_pos hs_le_rpow
      rw [Real.log_rpow hlogX_pos] at h1
      have hmul : (1 - δ') * Real.log (Real.log (X : ℝ)) ≤ 1 * Real.log (Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ'_pos]) hloglogX_pos.le
      linarith only [h1, hmul]
    have hloglogX_le_rpow : Real.log (Real.log (X : ℝ)) ≤
        (Real.log (X : ℝ)) ^ (δ - δ') / (δ - δ') :=
      log_le_rpow_div_cor hgap_pos hlogX_pos
    have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
    have h_nout_rpow_le : (Real.log (n_out : ℝ)) ^ (1 - δ) ≤ 2 * (Real.log (X : ℝ)) ^ (1 - δ) := by
      have hlog_nout_nn : 0 ≤ Real.log (n_out : ℝ) := by
        have : 1 ≤ n_out := by dsimp [n_out]; omega
        exact Real.log_nonneg (by exact_mod_cast this)
      have h1 := Real.rpow_le_rpow hlog_nout_nn hlog_nout_le h1δ_pos.le
      rw [Real.mul_rpow (by norm_num) hlogX_pos.le] at h1
      have h2_le : (2 : ℝ) ^ (1 - δ) ≤ 2 := by
        have hpow : (2 : ℝ) ^ (1 - δ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hδ0])
        rwa [Real.rpow_one] at hpow
      exact h1.trans (mul_le_mul_of_nonneg_right h2_le (by positivity))
    have hk_ge_target : c' * (Real.log (n_out : ℝ)) ^ (1 - δ) ≤ (k : ℝ) := by
      have hdiv_logs : (s : ℝ) / ((Real.log (X : ℝ)) ^ (δ - δ') / (δ - δ')) ≤
          (s : ℝ) / Real.log (s : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlogs_pos (hlogs_le.trans hloglogX_le_rpow)
      have h_exp_split : (Real.log (X : ℝ)) ^ (1 - δ') / (Real.log (X : ℝ)) ^ (δ - δ') =
          (Real.log (X : ℝ)) ^ (1 - δ) := by
        rw [← Real.rpow_sub hlogX_pos]
        congr 1; ring
      calc c' * (Real.log (n_out : ℝ)) ^ (1 - δ)
          ≤ c' * (2 * (Real.log (X : ℝ)) ^ (1 - δ)) :=
            mul_le_mul_of_nonneg_left h_nout_rpow_le hc'.le
        _ = c_CD * ((1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (1 - δ) * (δ - δ')) := by
            dsimp [c']; ring
        _ = c_CD * (((1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (1 - δ')) /
              ((Real.log (X : ℝ)) ^ (δ - δ') / (δ - δ'))) := by
            rw [← h_exp_split, div_div_eq_mul_div]; ring
        _ ≤ c_CD * ((s : ℝ) / ((Real.log (X : ℝ)) ^ (δ - δ') / (δ - δ'))) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hs_ge_half (by positivity)) hc_CD.le
        _ ≤ c_CD * ((s : ℝ) / Real.log (s : ℝ)) := mul_le_mul_of_nonneg_left hdiv_logs hc_CD.le
        _ ≤ (k : ℝ) := hk_lb
    exact ⟨n_out, hN_le_n_out, hk_ge_target.trans (Nat.cast_le.mpr hadd_ge_k)⟩
  refine ⟨⟨c', hc', hfreq⟩, ?_⟩
  have hfreq_ereal : ∃ᶠ n : ℕ in Filter.atTop,
      (c' : EReal) ≤
        ((((addRepFun a n : ℝ) / (Real.log (n : ℝ)) ^ (1 - δ)) : ℝ) : EReal) := by
    refine (hfreq.and_eventually (Filter.eventually_gt_atTop 2)).mono fun n ⟨hn_le, hn2⟩ ↦ ?_
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hden_pos : 0 < (Real.log (n : ℝ)) ^ (1 - δ) := Real.rpow_pos_of_pos hlogn_pos _
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hden_pos).mpr hn_le)
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hc')
    (Filter.le_limsup_of_frequently_le hfreq_ereal (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩))

/-- **Section 6 conditional consequence for Erdős's function $f(n)$** (`main.tex` line 1100):
assuming Conjecture 6.2 (`Nat.QuantitativeDicksonConjecture`), for any $0 < \delta < 1$,
$\limsup_{n \to \infty} f(n) / (\log n)^{1 - \delta} > 0$. -/
theorem section6_conditional_erdosRepFun_limsup
    (hConj : Nat.QuantitativeDicksonConjecture) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∃ c' > 0, ∃ᶠ n : ℕ in Filter.atTop,
      c' * (Real.log (n : ℝ)) ^ (1 - δ) ≤ (erdosRepFun n : ℝ)) ∧
    (0 : EReal) < Filter.limsup
      (fun n : ℕ ↦ ((((erdosRepFun n : ℝ) / (Real.log (n : ℝ)) ^ (1 - δ)) : ℝ) : EReal))
      Filter.atTop := by
  let a : ℕ → ℕ := fun i ↦ 2 ^ (i + 1)
  have ha : StrictMono a := fun i j hij ↦
    Nat.pow_lt_pow_right one_lt_two (Nat.add_lt_add_right hij 1)
  have ha_pos : ∀ i : ℕ, 1 ≤ a i := fun _ ↦ Nat.one_le_two_pow
  have hA_inf : ∃ᶠ m : ℕ in Filter.atTop,
      (Real.log (m : ℝ)) ^ (1 : ℝ) < (seqCount a (m : ℝ) : ℝ) := by
    rw [Filter.frequently_atTop]
    intro N
    let k : ℕ := max N 1
    let m : ℕ := 2 ^ k
    have hk_le_m : N ≤ m := (le_max_left N 1).trans (Nat.lt_two_pow_self.le : k ≤ 2 ^ k)
    refine ⟨m, hk_le_m, ?_⟩
    have hk_pos : 1 ≤ k := le_max_right N 1
    have hk_lt_seq : k - 1 < seqCount a (m : ℝ) := by
      rw [lt_seqCount_natCast_iff ha ha_pos]
      change 2 ^ (k - 1 + 1) ≤ 2 ^ k
      rw [Nat.sub_add_cancel hk_pos]
    have hk_le_seq : (k : ℝ) ≤ (seqCount a (m : ℝ) : ℝ) := by
      exact_mod_cast (by omega : k ≤ seqCount a (m : ℝ))
    have hlogm : (Real.log (m : ℝ)) ^ (1 : ℝ) = (k : ℝ) * Real.log 2 := by
      rw [Real.rpow_one]
      change Real.log (((2 ^ k : ℕ) : ℝ)) = (k : ℝ) * Real.log 2
      push_cast
      exact Real.log_pow 2 k
    have hk_R : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    rw [hlogm]
    exact lt_of_lt_of_le ((mul_lt_iff_lt_one_right hk_R).mpr log_two_lt_one_cor) hk_le_seq
  have hres := section6_conditional_addRepFun_limsup hConj hδ0 hδ1 (α := 1)
    (by linarith) ha ha_pos hA_inf
  have heq : ∀ n : ℕ, addRepFun a n = erdosRepFun n := fun n ↦ by
    dsimp [a]; exact (erdosRepFun_eq_addRepFun n).symm
  simpa only [heq] using hres

end Romanov

end Papers.arxiv_2204_12287
