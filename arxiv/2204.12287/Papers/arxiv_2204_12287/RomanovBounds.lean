module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Gao Chen, Yuchen Ding, "Quantitative
   results of the Romanov type representation functions", arXiv:2204.12287 (v1),
   https://arxiv.org/abs/2204.12287, DOI: https://doi.org/10.1093/qmath/haad022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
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
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2204_12287.LinearClustersDensity

/-!
# Quantitative Romanov-Type Representation Bounds (Theorem `\ref{thm1}` and Corollary `\ref{cor1}`)

This module formalizes Theorem `\ref{thm1}`, Erdős's 1950 representation-function conjecture,
Corollary `\ref{cor1}`, and its specialization remarks (`a_i = 2^i` and `a_i = 2^{p_i}`) from
Sections 1 and 4 of Yong-Gao Chen and Yuchen Ding, *Quantitative results of the Romanov type
representation functions* (`arXiv:2204.12287`), inside `Papers.arxiv_2204_12287.Romanov`.

All results derive from `LinearClusters.theorem_M` (via the allowlisted Maynard dense-clusters
megatheorem `Int.maynard_dense_clusters`). Quantitative density corollaries
(`Corollary \ref{cor1a}`, `Corollary \ref{cor2}`, and Remark) and Section 6 conditional
consequences of `Nat.QuantitativeDicksonConjecture` live in
`Papers.arxiv_2204_12287.RomanovCorollaries`.

## Main declarations

- `Papers.arxiv_2204_12287.Romanov.theorem_1`: Theorem `\ref{thm1}` giving at least
  $x^{1/\alpha} \exp(-c (\log x)^\alpha)$ integers $n \in [(x \log\log x)^{1/\alpha},
  2 (x \log\log x)^{1/\alpha})$ with at least $c' \log\log n$ representations
  $\ell_i n = p + a_i$.
- `Papers.arxiv_2204_12287.Romanov.theorem_1_seq`: sequence-index variant of `theorem_1`.
- `Papers.arxiv_2204_12287.Romanov.erdos_1950_conjecture`: Erdős's 1950 representation-function
  conjecture deduced from `theorem_1`.
- `Papers.arxiv_2204_12287.Romanov.corollary_cor1`: Corollary `\ref{cor1}` showing
  $\limsup_{n \to \infty} f_{\mathscr{A}, \mathscr{L}}(n) / \log\log n > 0$.
- `Papers.arxiv_2204_12287.Romanov.remark_cor1_erdos`,
  `Papers.arxiv_2204_12287.Romanov.remark_cor1_prime_exp`: Remark following Corollary `\ref{cor1}`
  specializing to $a_i = 2^i$ (Erdős) and $a_i = 2^{p_i}$ (Ding--Zhou).

## Source correspondence

- `main.tex`:
  - Section 1, Conjecture (Erdős 1950) (lines 184–189): `erdos_1950_conjecture`.
  - Section 1, Theorem `\ref{thm1}` (lines 221–230) and Section 4 proof (lines 899–947):
    `theorem_1`.
  - Section 1, Corollary `\ref{cor1}` (lines 238–243) and Section 4 proof (lines 950–964):
    `corollary_cor1`.
  - Section 1, Remark after Corollary `\ref{cor1}` (lines 245–250): `remark_cor1_erdos`,
    `remark_cor1_prime_exp`.

## Formalization Notes

None. (In the proof of Theorem `\ref{thm1}` at `main.tex` lines 939–944, shifting $n \in [X, 2X)$
to $\tilde{n} = n + a_t$ can push at most $a_t \le x$ integers across $2X$; removing those at most
$x = o(X \exp(-C_0 (\log X)^\alpha))$ indices preserves the stated bound.)
-/

public section

namespace Papers.arxiv_2204_12287.Romanov

open Finset Real Filter

/-! ### 1. Analytic Growth and Comparison Helpers -/

private lemma log_le_rpow_div_romanov {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    Real.log u ≤ u ^ δ / δ := by
  have h1 : Real.log (u ^ δ) ≤ u ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu δ)
  rw [Real.log_rpow hu] at h1
  rw [le_div_iff₀ hδ]
  linarith

private lemma exists_log_log_log_le_mul_log {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ X ∧
      ∀ x : ℝ, X ≤ x → Real.log (Real.log (Real.log x)) ≤ ε * Real.log x := by
  let M : ℝ := max (Real.exp (Real.exp 1)) ((2 / ε) ^ 2)
  let X : ℝ := max (Real.exp (Real.exp (Real.exp 1))) (Real.exp M)
  refine ⟨X, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx_e3 : Real.exp (Real.exp (Real.exp 1)) ≤ x := (le_max_left _ _).trans hx
  have hx_M : Real.exp M ≤ x := (le_max_right _ _).trans hx
  have hM_le_logx : M ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos M) hx_M
    rwa [Real.log_exp] at this
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp (Real.exp 1) ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_e3
      rwa [Real.log_exp] at this
    have h3 : (3 : ℝ) ≤ Real.exp (Real.exp 1) := by
      linarith [Real.add_one_le_exp (Real.exp 1), Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hlogx_pos : 0 < Real.log x := lt_trans zero_lt_one hlogx_gt1
  have hloglogx_pos : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
  have hlog3_le : Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log x) :=
    (Real.log_le_sub_one_of_pos hloglogx_pos).trans (by linarith)
  have hlog2_le : Real.log (Real.log x) ≤ 2 * Real.sqrt (Real.log x) := by
    have h := log_le_rpow_div_romanov (δ := 1 / 2) (u := Real.log x) (by norm_num) hlogx_pos
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hsqrt_le : 2 / ε ≤ Real.sqrt (Real.log x) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / ε)]
    exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hM_le_logx)
  have hmul : 2 * Real.sqrt (Real.log x) ≤ ε * Real.log x := by
    have h1 : (2 / ε) * Real.sqrt (Real.log x) ≤
        Real.sqrt (Real.log x) * Real.sqrt (Real.log x) :=
      mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hlogx_pos.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    calc 2 * Real.sqrt (Real.log x) = ε * ((2 / ε) * Real.sqrt (Real.log x)) := by
          field_simp [hε.ne']
      _ ≤ ε * Real.log x := h2
  linarith

private lemma exists_rpow_le_mul_exp_half_romanov {C₀ α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    ∃ X : ℝ, Real.exp (Real.exp 2) ≤ X ∧
      ∀ x : ℝ, X ≤ x →
        x ^ α ≤ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) ∧
        C₀ * (Real.log x) ^ α ≤ (1 / 4 : ℝ) * Real.log x := by
  let δ : ℝ := 1 - α
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let B₁ : ℝ := max (Real.exp 2) ((4 * max C₀ 1) ^ (1 / δ))
  let B₂ : ℝ := (Real.log 2) / (1 / 2 - α)
  let X : ℝ := max (Real.exp B₁) (Real.exp B₂)
  refine ⟨X, (Real.exp_le_exp.mpr (le_max_left _ _)).trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx_B₁ : Real.exp B₁ ≤ x := (le_max_left _ _).trans hx
  have hx_B₂ : Real.exp B₂ ≤ x := (le_max_right _ _).trans hx
  have hB₁_le : B₁ ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos B₁) hx_B₁; rwa [Real.log_exp] at this
  have hB₂_le : B₂ ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos B₂) hx_B₂; rwa [Real.log_exp] at this
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos B₁) hx_B₁
  have hlogx_pos : 0 < Real.log x := by
    have : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith [(le_max_left _ _).trans hB₁_le]
  constructor
  · have hmul : Real.log 2 ≤ (1 / 2 - α) * Real.log x := by
      have h1 := mul_le_mul_of_nonneg_left hB₂_le (by linarith : 0 ≤ 1 / 2 - α)
      dsimp [B₂] at h1
      rwa [mul_div_cancel₀ _ (by linarith)] at h1
    have hlog_le : Real.log (x ^ α) ≤ Real.log ((1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx_pos _).ne',
        Real.log_rpow hx_pos, Real.log_rpow hx_pos, show Real.log (1 / 2 : ℝ) = -Real.log 2 by
          rw [one_div, Real.log_inv]]
      linarith
    rw [← Real.exp_log (Real.rpow_pos_of_pos hx_pos α),
      ← Real.exp_log (by positivity : 0 < (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ))]
    exact Real.exp_le_exp.mpr hlog_le
  · have h1 : (4 * max C₀ 1) ^ (1 / δ) ≤ Real.log x := (le_max_right _ _).trans hB₁_le
    have hnn : 0 ≤ 4 * max C₀ 1 := by positivity
    have h2 : 4 * max C₀ 1 ≤ (Real.log x) ^ δ := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 hδ.le
      rwa [← Real.rpow_mul hnn, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hlogx_pos.le α)
    rw [← Real.rpow_add hlogx_pos, show δ + α = 1 by dsimp [δ]; ring, Real.rpow_one] at h3
    have h4 : C₀ * (Real.log x) ^ α ≤ max C₀ 1 * (Real.log x) ^ α :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlogx_pos.le α)
    linarith

private lemma exists_rpow_ge_mul_log_log_romanov {α : ℝ} (hα : 0 < α) :
    ∃ X : ℝ, Real.exp (Real.exp 2) ≤ X ∧
      ∀ x : ℝ, X ≤ x → Real.exp ((1 / 2) * α * Real.log (Real.log (3 * x))) ≤
        0.8 * α ^ α * (Real.log x) ^ α := by
  let M : ℝ := (2 / α) * max (-Real.log (0.8 * α ^ α)) 1 + Real.log 3 + 2
  let X : ℝ := Real.exp (Real.exp M)
  have hM_ge2 : 2 ≤ M := by
    have : 0 ≤ (2 / α) * max (-Real.log (0.8 * α ^ α)) 1 := by positivity
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    dsimp [M]; linarith
  refine ⟨X, Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hM_ge2), fun x hx ↦ ?_⟩
  have hx_e2 : Real.exp (Real.exp 2) ≤ x :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hM_ge2)).trans hx
  have hlogx_gt2 : 2 < Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_e2
    rw [Real.log_exp] at this
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hM_le : M ≤ Real.log (Real.log x) := by
    have h1 := Real.log_le_log (Real.exp_pos (Real.exp M)) hx
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos M) h1
    rwa [Real.log_exp] at h2
  have hloglog3x_le : Real.log (Real.log (3 * x)) ≤ Real.log (Real.log x) + 1 := by
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_e2
    have hlog3x : Real.log (3 * x) ≤ 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) hx_pos.ne']
      have h3_le : Real.log 3 ≤ Real.log x := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        have hlog3_le2 : Real.log 3 ≤ 2 := by
          simpa [Real.log_exp] using Real.log_le_log (by norm_num) h3e
        linarith
      linarith
    have h1lt3x : 1 < 3 * x := by
      have hx_gt1 : (1 : ℝ) < x := by
        have h1 : (1 : ℝ) < Real.exp (Real.exp 2) := by
          have h2 : 0 < Real.exp 2 := Real.exp_pos 2
          linarith [Real.add_one_le_exp (Real.exp 2)]
        exact h1.trans_le hx_e2
      linarith
    have h := Real.log_le_log (Real.log_pos h1lt3x) hlog3x
    rw [Real.log_mul (by norm_num) hlogx_pos.ne'] at h
    have hlog2_le1 : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  have htarget : (1 / 2) * α * Real.log (Real.log (3 * x)) ≤
      Real.log (0.8 * α ^ α * (Real.log x) ^ α) := by
    have hlogx_gt1 : 1 < Real.log x := by linarith
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hlogx_pos α).ne',
      Real.log_rpow hlogx_pos]
    have hneg_le : -Real.log (0.8 * α ^ α) ≤ (α / 2) * Real.log (Real.log x) - (α / 2) := by
      have h1 : (2 / α) * (-Real.log (0.8 * α ^ α)) + 1 ≤ Real.log (Real.log x) := by
        have hm1 : (2 / α) * (-Real.log (0.8 * α ^ α)) ≤
            (2 / α) * max (-Real.log (0.8 * α ^ α)) 1 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        have hm2 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        dsimp [M] at hM_le
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α / 2)
      calc -Real.log (0.8 * α ^ α)
          = (α / 2) * ((2 / α) * (-Real.log (0.8 * α ^ α)) + 1) - (α / 2) := by
            field_simp [hα.ne']; ring
        _ ≤ (α / 2) * Real.log (Real.log x) - (α / 2) := by linarith
    have hmul_ll : (1 / 2) * α * Real.log (Real.log (3 * x)) ≤
        (1 / 2) * α * (Real.log (Real.log x) + 1) :=
      mul_le_mul_of_nonneg_left hloglog3x_le (by positivity)
    linarith [hmul_ll, hneg_le]
  calc Real.exp ((1 / 2) * α * Real.log (Real.log (3 * x)))
      ≤ Real.exp (Real.log (0.8 * α ^ α * (Real.log x) ^ α)) := Real.exp_le_exp.mpr htarget
    _ = 0.8 * α ^ α * (Real.log x) ^ α := Real.exp_log (by positivity)

private lemma exists_rpow_log_log_le_mul_exp {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∃ X : ℝ, Real.exp (Real.exp 2) ≤ X ∧
      ∀ x : ℝ, X ≤ x →
        2 * (Real.log (Real.log x)) ^ (1 / α) ≤ c * Real.exp ((Real.log x) ^ α) := by
  let K : ℝ := max (Real.log (2 / c)) 0
  let B : ℝ := max (Real.exp 2) (max ((2 * K) ^ (1 / α)) ((4 / α ^ 2) ^ (2 / α)))
  let X : ℝ := Real.exp B
  have hB_e2 : Real.exp 2 ≤ B := le_max_left _ _
  refine ⟨X, Real.exp_le_exp.mpr hB_e2, fun x hx ↦ ?_⟩
  have hB_le : B ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos B) hx
    rwa [Real.log_exp] at this
  have hlogx_gt2 : 2 < Real.log x := by
    have h1 : Real.exp 2 ≤ Real.log x := hB_e2.trans hB_le
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have hK_le : K ≤ (1 / 2) * (Real.log x) ^ α := by
    have h1 : (2 * K) ^ (1 / α) ≤ Real.log x :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hB_le)
    have hnn : 0 ≤ 2 * K := by positivity
    have h2 : 2 * K ≤ (Real.log x) ^ α := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 hα.le
      rwa [← Real.rpow_mul hnn, one_div_mul_cancel hα.ne', Real.rpow_one] at h
    linarith
  have hhalf_le : (4 / α ^ 2) ≤ (Real.log x) ^ (α / 2) := by
    have h1 : (4 / α ^ 2) ^ (2 / α) ≤ Real.log x :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hB_le)
    have hnn : 0 ≤ (4 : ℝ) / α ^ 2 := by positivity
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 (by positivity : 0 ≤ α / 2)
    rwa [← Real.rpow_mul hnn, show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'],
      Real.rpow_one] at h2
  have hlog3_le : Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log x) :=
    (Real.log_le_sub_one_of_pos hloglogx_pos).trans (by linarith)
  have hlog2_le : Real.log (Real.log x) ≤ (Real.log x) ^ (α / 2) / (α / 2) :=
    log_le_rpow_div_romanov (by positivity) hlogx_pos
  have hterm1 : (1 / α) * Real.log (Real.log (Real.log x)) ≤ (1 / 2) * (Real.log x) ^ α := by
    have hmul1 : (1 / α) * Real.log (Real.log (Real.log x)) ≤
        (2 / α ^ 2) * (Real.log x) ^ (α / 2) := by
      calc (1 / α) * Real.log (Real.log (Real.log x))
          ≤ (1 / α) * ((Real.log x) ^ (α / 2) / (α / 2)) :=
            mul_le_mul_of_nonneg_left (hlog3_le.trans hlog2_le) (by positivity)
        _ = (2 / α ^ 2) * (Real.log x) ^ (α / 2) := by ring
    have hmul2 : (2 / α ^ 2) * (Real.log x) ^ (α / 2) ≤
        ((1 / 2) * (Real.log x) ^ (α / 2)) * (Real.log x) ^ (α / 2) := by
      have hcoef : 2 / α ^ 2 ≤ (1 / 2) * (Real.log x) ^ (α / 2) := by
        have heq : 2 / α ^ 2 = (1 / 2 : ℝ) * (4 / α ^ 2) := by ring
        linarith
      exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hlogx_pos.le _)
    have hadd : (Real.log x) ^ (α / 2) * (Real.log x) ^ (α / 2) = (Real.log x) ^ α := by
      rw [← Real.rpow_add hlogx_pos, show α / 2 + α / 2 = α by ring]
    linarith
  have hlog_ineq : Real.log (2 * (Real.log (Real.log x)) ^ (1 / α)) ≤
      Real.log (c * Real.exp ((Real.log x) ^ α)) := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hloglogx_pos _).ne',
      Real.log_rpow hloglogx_pos, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hsub : Real.log 2 - Real.log c = Real.log (2 / c) :=
      (Real.log_div (by norm_num) hc.ne').symm
    have hleK : Real.log 2 - Real.log c ≤ K := hsub ▸ le_max_left _ _
    linarith
  rw [← Real.exp_log (by positivity : 0 < 2 * (Real.log (Real.log x)) ^ (1 / α)),
    ← Real.exp_log (by positivity : 0 < c * Real.exp ((Real.log x) ^ α))]
  exact Real.exp_le_exp.mpr hlog_ineq

private lemma limsup_ereals_pos_of_frequently {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∃ᶠ n : ℕ in Filter.atTop, c ≤ f n) :
    (0 : EReal) < Filter.limsup (fun n : ℕ ↦ (f n : EReal)) Filter.atTop := by
  have hc_le : (c : EReal) ≤ Filter.limsup (fun n : ℕ ↦ (f n : EReal)) Filter.atTop := by
    refine Filter.le_limsup_of_frequently_le ?_ ?_
    · exact hf.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn
    · exact Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hc) hc_le

/-! ### 2. Theorem `\ref{thm1}` and Erdős's 1950 Conjecture -/

/-- **Theorem `\ref{thm1}`** (`main.tex` lines 221–230): for $0 < \alpha < 1/4$, there exist
positive constants $c, c'$ and $x_0 \ge e^{e^2}$ depending only on $\alpha$ such that for all
$x \ge x_0$ and any $t > (\log x)^\alpha$ pairs $(a_i, \ell_i)$ of positive integers with
$a_1 < \dots < a_t \le x$, $1 \le \ell_i < 0.9 \log\log x$, and $\gcd(\ell_i, a_i) = 1$, there are
at least $x^{1/\alpha} \exp(-c (\log x)^\alpha)$ integers
$n \in [(x \log\log x)^{1/\alpha}, 2 (x \log\log x)^{1/\alpha})$ admitting at least $c' \log\log n$
representations $\ell_i n = p + a_i$ with $p$ prime and $1 \le i \le t$. -/
theorem theorem_1 {α : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4) :
    ∃ c c' x₀ : ℝ, 0 < c ∧ 0 < c' ∧ Real.exp (Real.exp 2) ≤ x₀ ∧
      ∀ {x : ℝ} {t : ℕ} {a ℓ : Fin t → ℕ},
        x₀ ≤ x → (Real.log x) ^ α < (t : ℝ) →
        StrictMono a → (∀ i : Fin t, 1 ≤ a i) → (∀ i : Fin t, (a i : ℝ) ≤ x) →
        (∀ i : Fin t, 1 ≤ ℓ i ∧ (ℓ i : ℝ) < 0.9 * Real.log (Real.log x) ∧
          Nat.Coprime (ℓ i) (a i)) →
        x ^ (1 / α) * Real.exp (-c * (Real.log x) ^ α) ≤
          (((Finset.Ico ⌈(x * Real.log (Real.log x)) ^ (1 / α)⌉₊
              ⌈2 * (x * Real.log (Real.log x)) ^ (1 / α)⌉₊).filter fun n : ℕ ↦
              c' * Real.log (Real.log (n : ℝ)) ≤
                ({i : Fin t | ∃ p : ℕ, p.Prime ∧ ℓ i * n = p + a i}.ncard : ℝ)).card : ℝ) := by
  obtain ⟨C₀, c₀, x_M, hC₀, hc₀, hx_M_e2, hM⟩ := LinearClusters.theorem_M hα0 hα4
  obtain ⟨X₁, _, hX₁⟩ := exists_log_log_log_le_mul_log (ε := 0.05) (by norm_num)
  obtain ⟨X₃, _, hX₃⟩ := exists_rpow_le_mul_exp_half_romanov (C₀ := C₀) hα0 (by linarith)
  obtain ⟨X₄, _, hX₄⟩ := exists_rpow_ge_mul_log_log_romanov hα0
  have hα_pos_rpow : 0 < (0.8 : ℝ) * α ^ α := by positivity
  let M_k : ℝ := ((C₀ + 10) / (0.8 * α ^ α)) ^ (1 / α)
  let x_k : ℝ := Real.exp M_k
  let x_c₀ : ℝ := max ((2 / c₀) ^ 2) (Real.exp (Real.exp ((2 / c₀) ^ α)))
  let x₀ : ℝ := max (max (max x_M X₁) (max X₃ X₄)) (max x_k x_c₀)
  let c : ℝ := C₀ * (2 / α) ^ α
  let c' : ℝ := (1 / 2) * C₀⁻¹ * α
  have hc_pos : 0 < c := by positivity
  have hc'_pos : 0 < c' := by positivity
  have hx₀_e2 : Real.exp (Real.exp 2) ≤ x₀ :=
    hx_M_e2.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨c, c', x₀, hc_pos, hc'_pos, hx₀_e2,
    fun {x} {t} {a} {ℓ} hx ht_gt ha_mono ha_pos ha_le hℓ ↦ ?_⟩
  have hx_M : x_M ≤ x :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_X₁ : X₁ ≤ x :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_X₃ : X₃ ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx_X₄ : X₄ ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx_k : x_k ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_c₀ : x_c₀ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx_e2 : Real.exp (Real.exp 2) ≤ x := hx₀_e2.trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_e2
  have hx_gt1 : 1 < x := by
    have h1 : (1 : ℝ) < Real.exp (Real.exp 2) := by
      have h2 : 0 < Real.exp 2 := Real.exp_pos 2
      linarith [Real.add_one_le_exp (Real.exp 2)]
    exact h1.trans_le hx_e2
  have hlogx_ge_e2 : Real.exp 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_e2; rwa [Real.log_exp] at this
  have hlogx_gt2 : 2 < Real.log x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_ge2 : 2 ≤ Real.log (Real.log x) := by
    have h2 : Real.log (Real.exp 2) ≤ Real.log (Real.log x) :=
      Real.log_le_log (Real.exp_pos 2) hlogx_ge_e2
    rwa [Real.log_exp] at h2
  have hloglogx_pos : 0 < Real.log (Real.log x) := by linarith
  let X : ℝ := (x * Real.log (Real.log x)) ^ (1 / α)
  have hX_pow_α : X ^ α = x * Real.log (Real.log x) := by
    dsimp [X]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hx_le_X : x ≤ X := by
    have h1 : x ≤ x * Real.log (Real.log x) := by nlinarith only [hx_pos, hloglogx_ge2]
    have h1_le : 1 ≤ x * Real.log (Real.log x) := by nlinarith only [hx_gt1, hloglogx_ge2]
    have hpow : x * Real.log (Real.log x) ≤ X := by
      dsimp [X]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1_le
        (show (1 : ℝ) ≤ 1 / α by rw [le_div_iff₀ hα0]; linarith)
    linarith
  have hX_pos : 0 < X := lt_of_lt_of_le hx_pos hx_le_X
  have hx_M_X : x_M ≤ X := hx_M.trans hx_le_X
  have hx_X₃_X : X₃ ≤ X := hx_X₃.trans hx_le_X
  have hx_X₄_X : X₄ ≤ X := hx_X₄.trans hx_le_X
  have hlogX_eq : Real.log X = (1 / α) * (Real.log x + Real.log (Real.log (Real.log x))) := by
    dsimp [X]
    rw [Real.log_rpow (by positivity), Real.log_mul hx_pos.ne' hloglogx_pos.ne']
  have hlog3x_nn : 0 ≤ Real.log (Real.log (Real.log x)) := Real.log_nonneg (by linarith)
  have hlog3x_le : Real.log (Real.log (Real.log x)) ≤ 0.05 * Real.log x := hX₁ x hx_X₁
  have hlogX_pos : 0 < Real.log X := by rw [hlogX_eq]; positivity
  have hlogX_le_2 : Real.log X ≤ (2 / α) * Real.log x := by
    rw [hlogX_eq]
    have hsum : Real.log x + Real.log (Real.log (Real.log x)) ≤ 2 * Real.log x := by
      linarith only [hlogx_pos, hlog3x_le]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / α)
    exact hmul.trans_eq (by ring)
  have hlogX_ge_div : (1 / α) * Real.log x ≤ Real.log X := by
    rw [hlogX_eq]
    have hsum : Real.log x ≤ Real.log x + Real.log (Real.log (Real.log x)) := by
      linarith only [hlog3x_nn]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hlogx_le_logX : Real.log x ≤ Real.log X := by
    have h1 : (1 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
    calc Real.log x = 1 * Real.log x := (one_mul _).symm
      _ ≤ (1 / α) * Real.log x := mul_le_mul_of_nonneg_right h1 hlogx_pos.le
      _ ≤ Real.log X := hlogX_ge_div
  have h09_bound : 0.9 * α ^ α * (Real.log X) ^ α ≤ (Real.log x) ^ α := by
    have h1 : α * Real.log X ≤ 1.05 * Real.log x := by
      rw [hlogX_eq]
      have : α * ((1 / α) * (Real.log x + Real.log (Real.log (Real.log x)))) =
          Real.log x + Real.log (Real.log (Real.log x)) := by field_simp [hα0.ne']
      linarith only [this, hlog3x_le]
    have h2 : 0.9 * α * Real.log X ≤ Real.log x := by linarith only [h1, hlogx_pos]
    have hpow : (0.9 * α * Real.log X) ^ α ≤ (Real.log x) ^ α :=
      Real.rpow_le_rpow (by positivity) h2 hα0.le
    have hsplit : (0.9 * α * Real.log X) ^ α = (0.9 : ℝ) ^ α * (α ^ α * (Real.log X) ^ α) := by
      rw [mul_assoc 0.9, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    have h09_pow : (0.9 : ℝ) ≤ (0.9 : ℝ) ^ α := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (x := (0.9 : ℝ))
        (by norm_num) (by norm_num) (by linarith only [hα4] : α ≤ 1)
    calc 0.9 * α ^ α * (Real.log X) ^ α = 0.9 * (α ^ α * (Real.log X) ^ α) := by ring
      _ ≤ (0.9 : ℝ) ^ α * (α ^ α * (Real.log X) ^ α) :=
          mul_le_mul_of_nonneg_right h09_pow (by positivity)
      _ = (0.9 * α * Real.log X) ^ α := hsplit.symm
      _ ≤ (Real.log x) ^ α := hpow
  let k : ℕ := ⌊0.9 * α ^ α * (Real.log X) ^ α⌋₊
  have hk_le_real : (k : ℝ) ≤ 0.9 * α ^ α * (Real.log X) ^ α := Nat.floor_le (by positivity)
  have hk_lt_real : 0.9 * α ^ α * (Real.log X) ^ α - 1 < (k : ℝ) := by
    have hk_lt : 0.9 * α ^ α * (Real.log X) ^ α < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hk_lt]
  have hk_lt_t : k < t := by
    have hk_r : (k : ℝ) < (t : ℝ) := (hk_le_real.trans h09_bound).trans_lt ht_gt
    exact_mod_cast hk_r
  have ht_pos : 0 < t := Nat.zero_lt_of_lt hk_lt_t
  have hk_le_logX : (k : ℝ) ≤ (Real.log X) ^ α := by
    have hα_le1 : α ^ α ≤ 1 := Real.rpow_le_one hα0.le (by linarith only [hα4]) hα0.le
    have hcoef : 0.9 * α ^ α ≤ 1 := by linarith only [hα_le1]
    have hlogX_pow_nn : 0 ≤ (Real.log X) ^ α := Real.rpow_nonneg hlogX_pos.le α
    exact hk_le_real.trans (by nlinarith only [hcoef, hlogX_pow_nn])
  have h10_le_08 : C₀ + 10 ≤ 0.8 * α ^ α * (Real.log X) ^ α := by
    have hMk_le : M_k ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos M_k) hx_k; rwa [Real.log_exp] at this
    have h1 : (C₀ + 10) / (0.8 * α ^ α) ≤ (Real.log x) ^ α := by
      have hnn : 0 ≤ (C₀ + 10) / (0.8 * α ^ α) := by positivity
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hMk_le hα0.le
      rwa [← Real.rpow_mul hnn, one_div_mul_cancel hα0.ne', Real.rpow_one] at h
    have hC10_x : C₀ + 10 ≤ 0.8 * α ^ α * (Real.log x) ^ α :=
      ((div_le_iff₀ hα_pos_rpow).mp h1).trans_eq (mul_comm _ _)
    have hpow_le : (Real.log x) ^ α ≤ (Real.log X) ^ α :=
      Real.rpow_le_rpow hlogx_pos.le hlogx_le_logX hα0.le
    exact hC10_x.trans (mul_le_mul_of_nonneg_left hpow_le hα_pos_rpow.le)
  have hC₀_le_k : C₀ ≤ (k : ℝ) := by
    have h08_le : 0.8 * α ^ α * (Real.log X) ^ α ≤ 0.9 * α ^ α * (Real.log X) ^ α - 1 := by
      linarith only [h10_le_08, hC₀]
    linarith only [h10_le_08, h08_le, hk_lt_real]
  have hk_ge_08 : 0.8 * α ^ α * (Real.log X) ^ α ≤ (k : ℝ) := by
    linarith only [h10_le_08, hC₀, hk_lt_real]
  let t_last : Fin t := ⟨t - 1, Nat.sub_lt ht_pos Nat.one_pos⟩
  let a_last : ℕ := a t_last
  let emb_k : Fin k → Fin t := fun i ↦ ⟨i.1, i.2.trans hk_lt_t⟩
  let u : Fin k → ℕ := fun i ↦ ℓ (emb_k i)
  let v : Fin k → ℤ := fun i ↦ ((ℓ (emb_k i) * a_last : ℕ) : ℤ) - (a (emb_k i) : ℤ)
  have huv_cond : ∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) < 0.9 * Real.log (Real.log X) ∧
      0 ≤ v i ∧ (v i : ℝ) ≤ X ^ α ∧ IsCoprime (u i : ℤ) (v i) := by
    intro i
    obtain ⟨hℓ1, hℓ_lt, hℓ_cop⟩ := hℓ (emb_k i)
    have hloglog_le : Real.log (Real.log x) ≤ Real.log (Real.log X) :=
      Real.log_le_log hlogx_pos hlogx_le_logX
    have hu_lt : (u i : ℝ) < 0.9 * Real.log (Real.log X) := by
      linarith only [hℓ_lt, hloglog_le]
    have hi_lt_last : emb_k i < t_last := Fin.mk_lt_mk.mpr (by omega)
    have ha_lt : a (emb_k i) < a_last := ha_mono hi_lt_last
    have hv_nn : 0 ≤ v i := by
      dsimp [v]
      have hmul_ge : a_last ≤ ℓ (emb_k i) * a_last := Nat.le_mul_of_pos_left a_last hℓ1
      omega
    have hv_le : (v i : ℝ) ≤ X ^ α := by
      dsimp [v]
      have ha_last_le : (a_last : ℝ) ≤ x := ha_le t_last
      have hmul_le : (ℓ (emb_k i) : ℝ) * (a_last : ℝ) ≤
          (0.9 * Real.log (Real.log x)) * x :=
        mul_le_mul hℓ_lt.le ha_last_le (Nat.cast_nonneg _) (by positivity)
      rw [hX_pow_α]
      have hpush : ((ℓ (emb_k i) * a_last : ℕ) : ℝ) - (a (emb_k i) : ℝ) ≤
          (ℓ (emb_k i) : ℝ) * (a_last : ℝ) := by
        have hnn : (0 : ℝ) ≤ (a (emb_k i) : ℝ) := Nat.cast_nonneg _
        push_cast; linarith only [hnn]
      calc ((((ℓ (emb_k i) * a_last : ℕ) : ℤ) - (a (emb_k i) : ℤ) : ℤ) : ℝ)
          = ((ℓ (emb_k i) * a_last : ℕ) : ℝ) - (a (emb_k i) : ℝ) := by push_cast; ring
        _ ≤ (0.9 * Real.log (Real.log x)) * x := hpush.trans hmul_le
        _ ≤ x * Real.log (Real.log x) := by nlinarith only [hx_pos, hloglogx_pos]
    have hcop : IsCoprime (u i : ℤ) (v i) := by
      dsimp [u, v]
      have h1 : IsCoprime ((ℓ (emb_k i) : ℤ)) ((a (emb_k i) : ℤ)) :=
        Nat.isCoprime_iff_coprime.mpr hℓ_cop
      have h2 := (IsCoprime.neg_right h1).add_mul_left_right (a_last : ℤ)
      convert h2 using 1
      ring
    exact ⟨hℓ1, hu_lt, hv_nn, hv_le, hcop⟩
  have hinj : Function.Injective (fun i : Fin k ↦ (u i, v i)) := by
    intro i j hij
    have hu_eq : ℓ (emb_k i) = ℓ (emb_k j) := congrArg Prod.fst hij
    have hv_eq : ((ℓ (emb_k i) * a_last : ℕ) : ℤ) - (a (emb_k i) : ℤ) =
        ((ℓ (emb_k j) * a_last : ℕ) : ℤ) - (a (emb_k j) : ℤ) := congrArg Prod.snd hij
    rw [hu_eq] at hv_eq
    have ha_eq : a (emb_k i) = a (emb_k j) := by omega
    have h_emb : (emb_k i).1 = (emb_k j).1 := congrArg Fin.val (ha_mono.injective ha_eq)
    exact Fin.ext h_emb
  have hM_bound := hM hx_M_X hC₀_le_k hk_le_logX huv_cond hinj
  let S := (Int.dyadicFinset Set.univ X).filter (fun n : ℤ ↦
    C₀⁻¹ * Real.log (k : ℝ) ≤
      ((Int.primeClusterValues {p : ℕ | p.Prime} k u v n).card : ℝ))
  have hS_ge : c₀ * X * Real.exp (-C₀ * (Real.log X) ^ α) ≤ (S.card : ℝ) := hM_bound
  let S_good := S.filter (fun n : ℤ ↦ n + (a_last : ℤ) < (⌈2 * X⌉₊ : ℤ))
  let S_bad := S.filter (fun n : ℤ ↦ (⌈2 * X⌉₊ : ℤ) ≤ n + (a_last : ℤ))
  have hS_split : S.card ≤ S_good.card + S_bad.card := by
    have hsub : S ⊆ S_good ∪ S_bad := fun n hn ↦ by
      rcases lt_or_ge (n + (a_last : ℤ)) (⌈2 * X⌉₊ : ℤ) with hlt | hge
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hge⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hS_bad_le : (S_bad.card : ℝ) ≤ x := by
    have hsub : S_bad ⊆ Finset.Ico ((⌈2 * X⌉₊ : ℤ) - (a_last : ℤ)) (⌈2 * X⌉₊ : ℤ) := by
      intro n hn
      obtain ⟨hnS, hn_ge⟩ := Finset.mem_filter.mp hn
      have hn_dyad := Int.mem_dyadicFinset_iff.mp (Finset.mem_filter.mp hnS).1
      have hn_lt : n < (⌈2 * X⌉₊ : ℤ) := by
        have : (n : ℝ) < ((⌈2 * X⌉₊ : ℕ) : ℝ) := hn_dyad.2.1.trans_le (Nat.le_ceil (2 * X))
        exact_mod_cast this
      exact Finset.mem_Ico.mpr ⟨by omega, hn_lt⟩
    have hcard_le : S_bad.card ≤ a_last :=
      (Finset.card_le_card hsub).trans (by rw [Int.card_Ico]; omega)
    exact (Nat.cast_le.mpr hcard_le).trans (ha_le t_last)
  have hx_le_half : x ≤ (c₀ / 2) * X * Real.exp (-C₀ * (Real.log X) ^ α) := by
    obtain ⟨_, hC₀log⟩ := hX₃ X hx_X₃_X
    have hx_rpow : x ≤ X ^ (1 / 4 : ℝ) := by
      have h1 : x ≤ X ^ α := by
        rw [hX_pow_α]
        exact le_mul_of_one_le_right hx_pos.le (by linarith only [hloglogx_ge2])
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (hx_gt1.le.trans hx_le_X) hα4.le)
    have hexp_ge : X ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-C₀ * (Real.log X) ^ α) := by
      rw [Real.rpow_neg hX_pos.le, Real.rpow_def_of_pos hX_pos, ← Real.exp_neg, Real.exp_le_exp]
      linarith only [hC₀log]
    have hc₀_le : 1 ≤ (c₀ / 2) * X ^ (1 / 2 : ℝ) := by
      have h2c : (2 / c₀) ^ 2 ≤ X := (le_max_left _ _).trans (hx_c₀.trans hx_le_X)
      have hsq : 2 / c₀ ≤ X ^ (1 / 2 : ℝ) := by
        have hnn : 0 ≤ 2 / c₀ := by positivity
        have h := Real.rpow_le_rpow (by positivity) h2c (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← Real.rpow_natCast (2 / c₀) 2, ← Real.rpow_mul hnn,
          show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c₀ / 2)
      rwa [show (c₀ / 2) * (2 / c₀) = 1 by field_simp [hc₀.ne']] at hmul
    have hX_split : X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) = X * X ^ (-(1 / 4 : ℝ)) := by
      have hX_rhs : X * X ^ (-(1 / 4 : ℝ)) = X ^ ((1 : ℝ) + -(1 / 4 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one X]
        rw [← Real.rpow_add hX_pos]
      rw [hX_rhs, ← Real.rpow_add hX_pos]
      congr 1
      norm_num
    calc x ≤ X ^ (1 / 4 : ℝ) := hx_rpow
      _ = X ^ (1 / 4 : ℝ) * 1 := (mul_one _).symm
      _ ≤ X ^ (1 / 4 : ℝ) * ((c₀ / 2) * X ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hc₀_le (Real.rpow_nonneg hX_pos.le _)
      _ = (c₀ / 2) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
      _ = (c₀ / 2) * (X * X ^ (-(1 / 4 : ℝ))) := by rw [hX_split]
      _ ≤ (c₀ / 2) * (X * Real.exp (-C₀ * (Real.log X) ^ α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_ge hX_pos.le) (by positivity)
      _ = (c₀ / 2) * X * Real.exp (-C₀ * (Real.log X) ^ α) := by ring
  have hS_good_ge : (c₀ / 2) * X * Real.exp (-C₀ * (Real.log X) ^ α) ≤ (S_good.card : ℝ) := by
    have h1 : (S.card : ℝ) ≤ (S_good.card : ℝ) + (S_bad.card : ℝ) := by exact_mod_cast hS_split
    linarith only [hS_ge, h1, hS_bad_le, hx_le_half]
  have hc₀_X_ge : x ^ (1 / α) ≤ (c₀ / 2) * X := by
    have hX_split : X = x ^ (1 / α) * (Real.log (Real.log x)) ^ (1 / α) :=
      Real.mul_rpow hx_pos.le hloglogx_pos.le
    have hx_e2c : Real.exp (Real.exp ((2 / c₀) ^ α)) ≤ x :=
      (le_max_right _ _).trans hx_c₀
    have hloglog_ge : (2 / c₀) ^ α ≤ Real.log (Real.log x) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hx_e2c
      rw [Real.log_exp] at h1
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hrpow_ge : 2 / c₀ ≤ (Real.log (Real.log x)) ^ (1 / α) := by
      have h := Real.rpow_le_rpow (by positivity) hloglog_ge (by positivity : 0 ≤ 1 / α)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hα0.ne', Real.rpow_one] at h
    have hc_ge1 : 1 ≤ (c₀ / 2) * (Real.log (Real.log x)) ^ (1 / α) := by
      have h := mul_le_mul_of_nonneg_left hrpow_ge (by positivity : 0 ≤ c₀ / 2)
      rwa [show (c₀ / 2) * (2 / c₀) = 1 by field_simp [hc₀.ne']] at h
    calc x ^ (1 / α) = x ^ (1 / α) * 1 := (mul_one _).symm
      _ ≤ x ^ (1 / α) * ((c₀ / 2) * (Real.log (Real.log x)) ^ (1 / α)) :=
          mul_le_mul_of_nonneg_left hc_ge1 (Real.rpow_nonneg hx_pos.le _)
      _ = (c₀ / 2) * (x ^ (1 / α) * (Real.log (Real.log x)) ^ (1 / α)) := by ring
      _ = (c₀ / 2) * X := by rw [← hX_split]
  have hexp_c_le : Real.exp (-c * (Real.log x) ^ α) ≤ Real.exp (-C₀ * (Real.log X) ^ α) := by
    refine Real.exp_le_exp.mpr ?_
    have hpow : (Real.log X) ^ α ≤ (2 / α) ^ α * (Real.log x) ^ α := by
      have h := Real.rpow_le_rpow hlogX_pos.le hlogX_le_2 hα0.le
      rwa [Real.mul_rpow (by positivity) hlogx_pos.le] at h
    have hmul := mul_le_mul_of_nonneg_left hpow hC₀.le
    dsimp [c]
    linarith only [hmul]
  have hS_good_target : x ^ (1 / α) * Real.exp (-c * (Real.log x) ^ α) ≤ (S_good.card : ℝ) := by
    calc x ^ (1 / α) * Real.exp (-c * (Real.log x) ^ α)
        ≤ ((c₀ / 2) * X) * Real.exp (-C₀ * (Real.log X) ^ α) :=
          mul_le_mul hc₀_X_ge hexp_c_le (Real.exp_pos _).le (by positivity)
      _ = (c₀ / 2) * X * Real.exp (-C₀ * (Real.log X) ^ α) := by ring
      _ ≤ (S_good.card : ℝ) := hS_good_ge
  let F_out := (Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊).filter fun n : ℕ ↦
    c' * Real.log (Real.log (n : ℝ)) ≤
      ({i : Fin t | ∃ p : ℕ, p.Prime ∧ ℓ i * n = p + a i}.ncard : ℝ)
  have hS_good_le_F : S_good.card ≤ F_out.card := by
    refine Finset.card_le_card_of_injOn (fun n : ℤ ↦ n.toNat + a_last) ?_ ?_
    · intro n hn
      obtain ⟨hnS, hn_lt_ceil⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn_dyad, hn_cl⟩ := Finset.mem_filter.mp hnS
      obtain ⟨hn_X, hn_2X, _⟩ := Int.mem_dyadicFinset_iff.mp hn_dyad
      have hn_nn : 0 ≤ n := by
        have : (0 : ℝ) ≤ (n : ℝ) := hX_pos.le.trans hn_X
        exact_mod_cast this
      have hn_nat_cast : (n.toNat : ℝ) = (n : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hn_nn
      let m : ℕ := n.toNat + a_last
      have hm_ceil1 : ⌈X⌉₊ ≤ m := by
        have h1 : ⌈X⌉₊ ≤ n.toNat := Nat.ceil_le.mpr (by linarith only [hn_X, hn_nat_cast])
        omega
      have hm_ceil2 : m < ⌈2 * X⌉₊ := by
        have : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn_nn
        omega
      have hm_lt_3X : (m : ℝ) < 3 * X := by
        have hm_lt_ceil : (m : ℝ) < (⌈2 * X⌉₊ : ℝ) := by exact_mod_cast hm_ceil2
        have hceil_lt : (⌈2 * X⌉₊ : ℝ) < 2 * X + 1 := Nat.ceil_lt_add_one (by positivity)
        have hX1 : 1 ≤ X := hx_gt1.le.trans hx_le_X
        linarith only [hm_lt_ceil, hceil_lt, hX1]
      have hlogk_ge : (1 / 2) * α * Real.log (Real.log (3 * X)) ≤ Real.log (k : ℝ) := by
        have hk_bound := (hX₄ X hx_X₄_X).trans hk_ge_08
        have h := Real.log_le_log (Real.exp_pos _) hk_bound
        rwa [Real.log_exp] at h
      have hc'_le_cl : c' * Real.log (Real.log (m : ℝ)) ≤ C₀⁻¹ * Real.log (k : ℝ) := by
        have hm_ge_X : X ≤ (m : ℝ) := by
          have : (n.toNat : ℝ) = (n : ℝ) := hn_nat_cast
          have ha_nn : (0 : ℝ) ≤ (a_last : ℝ) := Nat.cast_nonneg _
          push_cast [m]
          linarith only [hn_X, this, ha_nn]
        have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
          have h1 : Real.log X ≤ Real.log (m : ℝ) := Real.log_le_log hX_pos hm_ge_X
          have h2 : 2 < Real.log X := hlogx_gt2.trans_le hlogx_le_logX
          linarith only [h1, h2]
        have hm_gt1 : (1 : ℝ) < (m : ℝ) := hx_gt1.trans_le (hx_le_X.trans hm_ge_X)
        have hloglogm_le : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (3 * X)) :=
          Real.log_le_log (Real.log_pos hm_gt1)
            (Real.log_le_log (lt_of_lt_of_le hX_pos hm_ge_X) hm_lt_3X.le)
        calc c' * Real.log (Real.log (m : ℝ))
            ≤ c' * Real.log (Real.log (3 * X)) := mul_le_mul_of_nonneg_left hloglogm_le hc'_pos.le
          _ = C₀⁻¹ * ((1 / 2) * α * Real.log (Real.log (3 * X))) := by dsimp [c']; ring
          _ ≤ C₀⁻¹ * Real.log (k : ℝ) := mul_le_mul_of_nonneg_left hlogk_ge (by positivity)
      have hrep_ge : (Int.primeClusterValues {p : ℕ | p.Prime} k u v n).card ≤
          {i : Fin t | ∃ p : ℕ, p.Prime ∧ ℓ i * m = p + a i}.ncard := by
        classical
        let G := Finset.univ.filter fun i : Fin t ↦ ∃ p : ℕ, p.Prime ∧ ℓ i * m = p + a i
        have hG_ge : (Int.primeClusterValues {p : ℕ | p.Prime} k u v n).card ≤ G.card := by
          refine Finset.card_le_card_of_surjOn
            (fun i : Fin t ↦ ((ℓ i * m : ℕ) : ℤ) - (a i : ℤ)) (fun z hz ↦ ?_)
          obtain ⟨⟨j, hj_eq⟩, p, hp_prime, hp_eq⟩ := Int.mem_primeClusterValues_iff.mp hz
          rw [Set.mem_ofPred_eq] at hp_prime
          have hm_eq : (m : ℤ) = n + (a_last : ℤ) := by
            dsimp [m]; omega
          have hp_lin : ((ℓ (emb_k j) * m : ℕ) : ℤ) = (p : ℤ) + (a (emb_k j) : ℤ) := by
            have hz_eq : (u j : ℤ) * n + v j = (p : ℤ) := hj_eq.trans hp_eq.symm
            dsimp [u, v] at hz_eq
            have hmul_m : ((ℓ (emb_k j) * m : ℕ) : ℤ) = (ℓ (emb_k j) : ℤ) * (m : ℤ) := by
              push_cast; rfl
            rw [hmul_m, hm_eq]
            linarith only [hz_eq]
          have hp_nat : ℓ (emb_k j) * m = p + a (emb_k j) := by exact_mod_cast hp_lin
          refine ⟨emb_k j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp_prime, hp_nat⟩, ?_⟩
          dsimp only
          rw [← hp_eq, hp_lin]
          ring
        have hG_ncard : G.card = {i : Fin t | ∃ p : ℕ, p.Prime ∧ ℓ i * m = p + a i}.ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1; ext i
          simp [G]
        exact hG_ncard ▸ hG_ge
      have hrep_real : c' * Real.log (Real.log (m : ℝ)) ≤
          ({i : Fin t | ∃ p : ℕ, p.Prime ∧ ℓ i * m = p + a i}.ncard : ℝ) :=
        hc'_le_cl.trans (hn_cl.trans (Nat.cast_le.mpr hrep_ge))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_ceil1, hm_ceil2⟩, hrep_real⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1_nn : 0 ≤ n₁ := by
        have h := (Int.mem_dyadicFinset_iff.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁).1).1).1
        have : (0 : ℝ) ≤ (n₁ : ℝ) := hX_pos.le.trans h
        exact_mod_cast this
      have h2_nn : 0 ≤ n₂ := by
        have h := (Int.mem_dyadicFinset_iff.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hn₂).1).1).1
        have : (0 : ℝ) ≤ (n₂ : ℝ) := hX_pos.le.trans h
        exact_mod_cast this
      have hnat : n₁.toNat = n₂.toNat := by dsimp only at heq; omega
      have hZ : (n₁.toNat : ℤ) = (n₂.toNat : ℤ) := congrArg Int.ofNat hnat
      rwa [Int.toNat_of_nonneg h1_nn, Int.toNat_of_nonneg h2_nn] at hZ
  exact hS_good_target.trans (by exact_mod_cast hS_good_le_F)

/-- Sequence form of `theorem_1` expressing the representation count via `extRepFun a ℓ n`
when $a_1 < a_2 < \dots$ is an infinite strictly increasing sequence of positive integers. -/
theorem theorem_1_seq {α : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4) :
    ∃ c c' x₀ : ℝ, 0 < c ∧ 0 < c' ∧ Real.exp (Real.exp 2) ≤ x₀ ∧
      ∀ {x : ℝ} {a ℓ : ℕ → ℕ},
        x₀ ≤ x → (Real.log x) ^ α < (seqCount a x : ℝ) →
        StrictMono a → (∀ i : ℕ, 1 ≤ a i) →
        (∀ i : ℕ, i < seqCount a x →
          1 ≤ ℓ i ∧ (ℓ i : ℝ) < 0.9 * Real.log (Real.log x) ∧ Nat.Coprime (ℓ i) (a i)) →
        x ^ (1 / α) * Real.exp (-c * (Real.log x) ^ α) ≤
          (((Finset.Ico ⌈(x * Real.log (Real.log x)) ^ (1 / α)⌉₊
              ⌈2 * (x * Real.log (Real.log x)) ^ (1 / α)⌉₊).filter fun n : ℕ ↦
              c' * Real.log (Real.log (n : ℝ)) ≤ (extRepFun a ℓ n : ℝ)).card : ℝ) := by
  obtain ⟨c, c', x₀, hc, hc', hx₀, h1⟩ := theorem_1 hα0 hα4
  refine ⟨c, c', x₀, hc, hc', hx₀, fun {x} {a} {ℓ} hx ht_gt ha ha_pos hℓ ↦ ?_⟩
  have hx0 : 0 ≤ x := (Real.exp_pos _).le.trans (hx₀.trans hx)
  let t : ℕ := seqCount a x
  let a' : Fin t → ℕ := fun i ↦ a i.1
  let ℓ' : Fin t → ℕ := fun i ↦ ℓ i.1
  have ha'_mono : StrictMono a' := fun i j hij ↦ ha hij
  have ha'_pos : ∀ i : Fin t, 1 ≤ a' i := fun i ↦ ha_pos i.1
  have ha'_le : ∀ i : Fin t, (a' i : ℝ) ≤ x := fun i ↦
    (lt_seqCount_iff ha ha_pos hx0).mp i.2
  have hℓ' : ∀ i : Fin t, 1 ≤ ℓ' i ∧ (ℓ' i : ℝ) < 0.9 * Real.log (Real.log x) ∧
      Nat.Coprime (ℓ' i) (a' i) := fun i ↦ hℓ i.1 i.2
  have hres := h1 hx ht_gt ha'_mono ha'_pos ha'_le hℓ'
  refine hres.trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_))
  rw [Finset.mem_filter] at hn ⊢
  obtain ⟨hn_Ico, hn_cnt⟩ := hn
  refine ⟨hn_Ico, hn_cnt.trans (Nat.cast_le.mpr ?_)⟩
  have hn_pos : 0 < x * Real.log (Real.log x) := by
    have hx_e2 : Real.exp (Real.exp 2) ≤ x := hx₀.trans hx
    have hlogx : Real.exp 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_e2; rwa [Real.log_exp] at this
    have hlog2 : 0 < Real.log (Real.log x) := Real.log_pos (by
      linarith [Real.add_one_le_exp (2 : ℝ)])
    exact mul_pos ((Real.exp_pos _).trans_le hx_e2) hlog2
  have hX_ge_x : x ≤ (x * Real.log (Real.log x)) ^ (1 / α) := by
    have hx_e2 : Real.exp (Real.exp 2) ≤ x := hx₀.trans hx
    have hlogx : Real.exp 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_e2; rwa [Real.log_exp] at this
    have hloglog : 2 ≤ Real.log (Real.log x) := by
      have h1 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (h1.trans hlogx)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have : Real.exp 2 ≤ Real.log x := hlogx
      have h3 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h5 : Real.exp 2 ≥ 4 := by nlinarith
      have h6 : Real.exp 2 ≤ Real.log x := hlogx
      have h7 : (2 : ℝ) ^ 2 ≤ Real.exp 2 := by linarith
      have h8 : Real.log (Real.exp 2) ≤ Real.log (Real.log x) :=
        Real.log_le_log (Real.exp_pos 2) hlogx
      rw [Real.log_exp] at h8
      linarith
    have h1 : x ≤ x * Real.log (Real.log x) := by nlinarith
    have h1_le : 1 ≤ x * Real.log (Real.log x) := by
      have hx1 : (1 : ℝ) ≤ x := by
        have h1 : (1 : ℝ) ≤ Real.exp (Real.exp 2) := by
          have h2 : 0 < Real.exp 2 := Real.exp_pos 2
          linarith [Real.add_one_le_exp (Real.exp 2)]
        exact h1.trans hx_e2
      nlinarith
    exact h1.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1_le
        (show (1 : ℝ) ≤ 1 / α by rw [le_div_iff₀ hα0]; linarith))
  have hx_le_n : x ≤ (n : ℝ) :=
    hX_ge_x.trans (Nat.ceil_le.mp (Finset.mem_Ico.mp hn_Ico).1)
  rw [extRepFun_eq_ncard]
  have hfin : {i : ℕ | i < seqCount a (n : ℝ) ∧ ∃ p : ℕ, p.Prime ∧ ℓ i * n = p + a i}.Finite :=
    (Set.finite_lt_nat (seqCount a (n : ℝ))).subset fun _ h ↦ h.1
  have hncard_le : {i : Fin t | ∃ p : ℕ, p.Prime ∧ ℓ' i * n = p + a' i}.ncard ≤
      {i : ℕ | i < seqCount a (n : ℝ) ∧ ∃ p : ℕ, p.Prime ∧ ℓ i * n = p + a i}.ncard := by
    refine Set.ncard_le_ncard_of_injOn Fin.val (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ hEq ↦ Fin.ext hEq) hfin
    refine ⟨?_, hi⟩
    have hi_le_x : (a i.1 : ℝ) ≤ x := ha'_le i
    exact (lt_seqCount_iff ha ha_pos (Nat.cast_nonneg n)).mpr (hi_le_x.trans hx_le_n)
  exact hncard_le

/-- **Conjecture (Erdős 1950)** (`main.tex` lines 184–189): deduced unconditionally from
`theorem_1` (taking $\alpha = 1 / 5$ and $\ell_i = 1$). For any constant $c \in \mathbb{R}$,
whenever $x$ is sufficiently large and $a_1 < a_2 < \dots < a_t \le x$ with $t > \log x$, there
exist infinitely many integers $n \in \mathbb{N}$ admitting strictly more than $c$ solutions to
$n = p + a_i$ ($p$ prime, $1 \le i \le t$). -/
theorem erdos_1950_conjecture (c_bound : ℝ) :
    ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ {x : ℝ} {t : ℕ} {a : Fin t → ℕ},
      x₀ ≤ x → Real.log x < (t : ℝ) →
      StrictMono a → (∀ i : Fin t, 1 ≤ a i) → (∀ i : Fin t, (a i : ℝ) ≤ x) →
      ∃ n : ℕ, c_bound < ({i : Fin t | ∃ p : ℕ, p.Prime ∧ n = p + a i}.ncard : ℝ) := by
  obtain ⟨c, c', x₁, hc, hc', hx₁_e2, h1⟩ :=
    theorem_1 (α := 1 / 5) (by norm_num) (by norm_num)
  let M : ℝ := max 1 ((max c_bound 0 + 1) / c')
  let x₀ : ℝ := max x₁ (Real.exp (Real.exp M))
  have hx₀_ge2 : 2 ≤ x₀ := by
    have h1_e2 : (2 : ℝ) ≤ Real.exp (Real.exp 2) := by
      have h2 : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      linarith [Real.add_one_le_exp (Real.exp 2)]
    exact h1_e2.trans (hx₁_e2.trans (le_max_left _ _))
  refine ⟨x₀, hx₀_ge2, fun {x} {t} {a} hx ht ha_mono ha_pos ha_le ↦ ?_⟩
  have hx₁_le : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx_M : Real.exp (Real.exp M) ≤ x := (le_max_right _ _).trans hx
  have hx_e2 : Real.exp (Real.exp 2) ≤ x := hx₁_e2.trans hx₁_le
  have hlogx_gt2 : 2 < Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_e2; rw [Real.log_exp] at this
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hlogx_gt1 : 1 < Real.log x := by linarith
  have hloglogx_ge2 : 2 ≤ Real.log (Real.log x) := by
    have h_e2 : Real.exp 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_e2; rwa [Real.log_exp] at this
    have h1 := Real.log_le_log (Real.exp_pos 2) h_e2; rwa [Real.log_exp] at h1
  have ht_rpow : (Real.log x) ^ (1 / 5 : ℝ) < (t : ℝ) := by
    have hle : (Real.log x) ^ (1 / 5 : ℝ) ≤ Real.log x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by norm_num : (1 / 5 : ℝ) ≤ 1)
    linarith
  have hres := h1 hx₁_le ht_rpow ha_mono ha_pos ha_le (fun _ ↦ ⟨le_rfl, by linarith, by simp⟩)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_e2
  have hcard_pos : (0 : ℝ) < (((Finset.Ico ⌈(x * Real.log (Real.log x)) ^ (1 / (1 / 5 : ℝ))⌉₊
      ⌈2 * (x * Real.log (Real.log x)) ^ (1 / (1 / 5 : ℝ))⌉₊).filter fun n : ℕ ↦
      c' * Real.log (Real.log (n : ℝ)) ≤
        ({i : Fin t | ∃ p : ℕ, p.Prime ∧ 1 * n = p + a i}.ncard : ℝ)).card : ℝ) :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hx_pos _) (Real.exp_pos _)) hres
  have hne : ((Finset.Ico ⌈(x * Real.log (Real.log x)) ^ (1 / (1 / 5 : ℝ))⌉₊
      ⌈2 * (x * Real.log (Real.log x)) ^ (1 / (1 / 5 : ℝ))⌉₊).filter fun n : ℕ ↦
      c' * Real.log (Real.log (n : ℝ)) ≤
        ({i : Fin t | ∃ p : ℕ, p.Prime ∧ 1 * n = p + a i}.ncard : ℝ)).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hcard_pos)
  obtain ⟨n, hn⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ico] at hn
  have hX_ge_x : x ≤ (x * Real.log (Real.log x)) ^ (1 / (1 / 5 : ℝ)) := by
    have h1 : x ≤ x * Real.log (Real.log x) := by nlinarith
    have h1_le : 1 ≤ x * Real.log (Real.log x) := by nlinarith
    exact h1.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le h1_le (by norm_num : (1 : ℝ) ≤ 1 / (1 / 5 : ℝ)))
  have hx_le_n : x ≤ (n : ℝ) := hX_ge_x.trans (Nat.ceil_le.mp hn.1.1)
  have hM_le_loglogn : M ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 : M ≤ Real.log (Real.log x) := by
      have h_eM := Real.log_le_log (Real.exp_pos _) hx_M
      rw [Real.log_exp] at h_eM
      have h_eM2 := Real.log_le_log (Real.exp_pos M) h_eM
      rwa [Real.log_exp] at h_eM2
    exact h1.trans (Real.log_le_log (by linarith) (Real.log_le_log hx_pos hx_le_n))
  have hc'_bound : c_bound < c' * Real.log (Real.log (n : ℝ)) := by
    have h1 : (max c_bound 0 + 1) / c' ≤ M := le_max_right _ _
    have h2 : max c_bound 0 + 1 ≤ M * c' := (div_le_iff₀ hc').mp h1
    have h3 : c' * M ≤ c' * Real.log (Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hM_le_loglogn hc'.le
    linarith [le_max_left c_bound 0]
  refine ⟨n, hc'_bound.trans_le ?_⟩
  simpa only [one_mul] using hn.2

/-! ### 3. Corollaries `\ref{cor1}`, `\ref{cor1a}`, `\ref{cor2}` and Remarks -/

/-- **Corollary `\ref{cor1}`** (`main.tex` lines 238–243, standing coprimality `(a_i, \ell_i) = 1`
from lines 118 and 234): if $\alpha > 0$, $\mathscr{A} = \{a_1 < a_2 < \dots\}$ satisfies
$\mathscr{A}(m) > (\log m)^\alpha$ for infinitely many $m$, and $\ell_m < 0.9 \log\log m$ for
sufficiently large $m$ with $\gcd(a_i, \ell_i) = 1$, then there exists $c' > 0$ such that
$f_{\mathscr{A}, \mathscr{L}}(n) \ge c' \log\log n$ for infinitely many $n$ (and hence
$\limsup_{n \to \infty} f_{\mathscr{A}, \mathscr{L}}(n) / \log\log n > 0$). -/
theorem corollary_cor1 {α : ℝ} (hα : 0 < α) {a ℓ : ℕ → ℕ}
    (ha : StrictMono a) (ha_pos : ∀ i : ℕ, 1 ≤ a i) (hℓ_pos : ∀ i : ℕ, 1 ≤ ℓ i)
    (hcop : ∀ i : ℕ, Nat.Coprime (ℓ i) (a i))
    (hA_inf : ∃ᶠ m : ℕ in Filter.atTop, (Real.log (m : ℝ)) ^ α < (seqCount a (m : ℝ) : ℝ))
    (hℓ_bound : ∀ᶠ m : ℕ in Filter.atTop, (ℓ m : ℝ) < 0.9 * Real.log (Real.log (m : ℝ))) :
    (∃ c' > 0, ∃ᶠ n : ℕ in Filter.atTop,
      c' * Real.log (Real.log (n : ℝ)) ≤ (extRepFun a ℓ n : ℝ)) ∧
    (0 : EReal) < Filter.limsup
      (fun n : ℕ ↦ (((extRepFun a ℓ n : ℝ) / Real.log (Real.log (n : ℝ))) : EReal))
      Filter.atTop := by
  let α₁ : ℝ := min α (1 / 5)
  have hα₁0 : 0 < α₁ := lt_min hα (by norm_num)
  have hα₁4 : α₁ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hα₁_le : α₁ ≤ α := min_le_left _ _
  obtain ⟨c, c', x₀, hc, hc', hx₀, hthm⟩ := theorem_1_seq hα₁0 hα₁4
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hℓ_bound
  let M₁ : ℕ := max M₀ 3
  let L_max : ℕ := (Finset.range (M₁ + 1)).sup ℓ
  let m_min : ℕ := max (M₁ + 1) (max ⌈x₀⌉₊ ⌈Real.exp (Real.exp ((L_max : ℝ) / 0.9 + 1))⌉₊)
  have hfreq_n : ∃ᶠ n : ℕ in Filter.atTop,
      c' * Real.log (Real.log (n : ℝ)) ≤ (extRepFun a ℓ n : ℝ) := by
    rw [Filter.frequently_atTop]
    intro N
    have hinf_m : ∃ m : ℕ, max N m_min ≤ m ∧
        (Real.log (m : ℝ)) ^ α < (seqCount a (m : ℝ) : ℝ) :=
      (Filter.frequently_atTop.mp hA_inf) (max N m_min)
    obtain ⟨m, hm_ge, hm_seq⟩ := hinf_m
    have hm_min : m_min ≤ m := (le_max_right _ _).trans hm_ge
    have hm_x₀ : x₀ ≤ (m : ℝ) :=
      (Nat.le_ceil x₀).trans (by exact_mod_cast ((le_max_left _ _).trans
        ((le_max_right _ _).trans hm_min)))
    have hm_e2 : Real.exp (Real.exp 2) ≤ (m : ℝ) := hx₀.trans hm_x₀
    have hm_gt1 : 1 < (m : ℝ) := by
      have h1 : (1 : ℝ) < Real.exp (Real.exp 2) := by
        have h2 : 0 < Real.exp 2 := Real.exp_pos 2
        linarith [Real.add_one_le_exp (Real.exp 2)]
      exact h1.trans_le hm_e2
    have hlogm_gt2 : 2 < Real.log (m : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hm_e2; rw [Real.log_exp] at this
      linarith [Real.add_one_le_exp (2 : ℝ)]
    have hm_seq₁ : (Real.log (m : ℝ)) ^ α₁ < (seqCount a (m : ℝ) : ℝ) :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by linarith) hα₁_le) hm_seq
    have h_succ : ∀ k : ℕ, k + 1 ≤ a k := fun k ↦ by
      induction k with
      | zero => exact ha_pos 0
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha (Nat.lt_succ_self k)))
    have hm_L : ∀ i : ℕ, i < seqCount a (m : ℝ) →
        1 ≤ ℓ i ∧ (ℓ i : ℝ) < 0.9 * Real.log (Real.log (m : ℝ)) ∧ Nat.Coprime (ℓ i) (a i) := by
      intro i hi
      refine ⟨hℓ_pos i, ?_, hcop i⟩
      rcases lt_or_ge i M₁ with hi_lt | hi_ge
      · have hle_sup : ℓ i ≤ L_max :=
          Finset.le_sup (f := ℓ) (Finset.mem_range.mpr (by omega))
        have hm_exp : Real.exp (Real.exp ((L_max : ℝ) / 0.9 + 1)) ≤ (m : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans
            ((le_max_right _ _).trans hm_min)))
        have hloglogm : (L_max : ℝ) / 0.9 + 1 ≤ Real.log (Real.log (m : ℝ)) := by
          have h1 := Real.log_le_log (Real.exp_pos _) hm_exp; rw [Real.log_exp] at h1
          have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
        have hmul := mul_le_mul_of_nonneg_left hloglogm (by norm_num : (0 : ℝ) ≤ 0.9)
        rw [mul_add, mul_div_cancel₀ _ (by norm_num)] at hmul
        have hi_R : (ℓ i : ℝ) ≤ (L_max : ℝ) := Nat.cast_le.mpr hle_sup
        linarith only [hi_R, hmul]
      · have hi3 : 3 ≤ i := (le_max_right M₀ 3).trans hi_ge
        have hmem := (lt_seqCount_natCast_iff ha ha_pos).mp hi
        have hi_lt_m : i < m := by have := h_succ i; omega
        have hi_gt1 : (1 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 1 < i)
        have hlogi_pos : 0 < Real.log (i : ℝ) := Real.log_pos hi_gt1
        have hloglog_le : Real.log (Real.log (i : ℝ)) ≤ Real.log (Real.log (m : ℝ)) :=
          Real.log_le_log hlogi_pos
            (Real.log_le_log (by linarith) (by exact_mod_cast hi_lt_m.le))
        have hℓi_lt := hM₀ i ((le_max_left M₀ 3).trans hi_ge)
        linarith
    have hres := hthm hm_x₀ hm_seq₁ ha ha_pos hm_L
    have hm_pos : 0 < (m : ℝ) := lt_trans zero_lt_one hm_gt1
    have hcard_pos :
        (0 : ℝ) < (((Finset.Ico ⌈((m : ℝ) * Real.log (Real.log (m : ℝ))) ^ (1 / α₁)⌉₊
            ⌈2 * ((m : ℝ) * Real.log (Real.log (m : ℝ))) ^ (1 / α₁)⌉₊).filter fun n : ℕ ↦
            c' * Real.log (Real.log (n : ℝ)) ≤ (extRepFun a ℓ n : ℝ)).card : ℝ) :=
      lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hm_pos _) (Real.exp_pos _)) hres
    have hne : ((Finset.Ico ⌈((m : ℝ) * Real.log (Real.log (m : ℝ))) ^ (1 / α₁)⌉₊
        ⌈2 * ((m : ℝ) * Real.log (Real.log (m : ℝ))) ^ (1 / α₁)⌉₊).filter fun n : ℕ ↦
        c' * Real.log (Real.log (n : ℝ)) ≤ (extRepFun a ℓ n : ℝ)).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hcard_pos)
    obtain ⟨n, hn⟩ := hne
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have hloglogm : 2 ≤ Real.log (Real.log (m : ℝ)) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h_e2 : Real.exp 2 ≤ Real.log (m : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hm_e2; rwa [Real.log_exp] at this
      have h2 := Real.log_le_log (Real.exp_pos 2) h_e2; rw [Real.log_exp] at h2
      exact h2
    have hm_le_X : (m : ℝ) ≤ ((m : ℝ) * Real.log (Real.log (m : ℝ))) ^ (1 / α₁) := by
      have h1 : (m : ℝ) ≤ (m : ℝ) * Real.log (Real.log (m : ℝ)) := by nlinarith
      have h1_le : 1 ≤ (m : ℝ) * Real.log (Real.log (m : ℝ)) := by nlinarith
      exact h1.trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1_le
          (show (1 : ℝ) ≤ 1 / α₁ by rw [le_div_iff₀ hα₁0]; linarith))
    have hm_le_n : m ≤ n := by
      have hR : (m : ℝ) ≤ (n : ℝ) := hm_le_X.trans (Nat.ceil_le.mp hn.1.1)
      exact_mod_cast hR
    have hN_le_m : N ≤ m := (le_max_left _ _).trans hm_ge
    exact ⟨n, hN_le_m.trans hm_le_n, hn.2⟩
  refine ⟨⟨c', hc', hfreq_n⟩, ?_⟩
  have hfreq_ereal : ∃ᶠ n : ℕ in Filter.atTop,
      (c' : EReal) ≤ (((extRepFun a ℓ n : ℝ) / Real.log (Real.log (n : ℝ))) : EReal) := by
    refine (hfreq_n.and_eventually (Filter.eventually_gt_atTop ⌈Real.exp (Real.exp 1)⌉₊)).mono
      fun n ⟨hn_le, hn_gt⟩ ↦ ?_
    have hn_e1 : Real.exp (Real.exp 1) < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hn_gt)
    have hlogn : Real.exp 1 < Real.log (n : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hn_e1; rwa [Real.log_exp] at this
    have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := by
      have := Real.log_lt_log (Real.exp_pos 1) hlogn; rw [Real.log_exp] at this
      linarith
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hloglogn_pos).mpr hn_le)
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hc')
    (Filter.le_limsup_of_frequently_le hfreq_ereal (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩))

private lemma log_two_lt_one_romanov : Real.log 2 < 1 := by
  have h_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h_two : (2 : ℝ) < Real.exp 1 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith
  simpa [Real.log_exp] using Real.log_lt_log zero_lt_two h_two

/-- **Remark after Corollary `\ref{cor1}` (Erdős 1950)** (`main.tex` lines 245–247): taking
$a_i = 2^{i+1}$ and $\ell_i = 1$ in `corollary_cor1` recovers Erdős's theorem
$\limsup_{n \to \infty} f(n) / \log\log n > 0$. -/
theorem remark_cor1_erdos :
    (∃ c' > 0, ∃ᶠ n : ℕ in Filter.atTop,
      c' * Real.log (Real.log (n : ℝ)) ≤ (erdosRepFun n : ℝ)) ∧
    (0 : EReal) < Filter.limsup
      (fun n : ℕ ↦ (((erdosRepFun n : ℝ) / Real.log (Real.log (n : ℝ))) : EReal))
      Filter.atTop := by
  let a : ℕ → ℕ := fun i ↦ 2 ^ (i + 1)
  let ℓ : ℕ → ℕ := fun _ ↦ 1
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
    exact lt_of_lt_of_le ((mul_lt_iff_lt_one_right hk_R).mpr log_two_lt_one_romanov) hk_le_seq
  have hℓ_bound : ∀ᶠ m : ℕ in Filter.atTop, (ℓ m : ℝ) < 0.9 * Real.log (Real.log (m : ℝ)) := by
    filter_upwards [Filter.eventually_gt_atTop ⌈Real.exp (Real.exp 2)⌉₊] with m hm
    have hm_e2 : Real.exp (Real.exp 2) < (m : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hm)
    have hlogm : Real.exp 2 < Real.log (m : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hm_e2; rwa [Real.log_exp] at this
    have hloglogm : 2 < Real.log (Real.log (m : ℝ)) := by
      have := Real.log_lt_log (Real.exp_pos 2) hlogm; rwa [Real.log_exp] at this
    dsimp [ℓ]; norm_num; linarith
  have hcor := corollary_cor1 (ℓ := ℓ) one_pos ha ha_pos (fun _ ↦ le_rfl)
    (fun i ↦ Nat.coprime_one_left (a i)) hA_inf hℓ_bound
  have heq : ∀ n : ℕ, extRepFun a ℓ n = erdosRepFun n := fun n ↦ by
    dsimp [a, ℓ]
    rw [extRepFun_const_one, ← erdosRepFun_eq_addRepFun]
  simpa only [heq] using hcor

/-- **Remark after Corollary `\ref{cor1}` (Ding--Zhou)** (`main.tex` lines 247–250): taking
$a_i = 2^{p_i}$ and $\ell_i = 1$ in `corollary_cor1` proves
$\limsup_{n \to \infty} f_{2^{\mathbb{P}}}(n) / \log\log n > 0$. -/
theorem remark_cor1_prime_exp :
    (∃ c' > 0, ∃ᶠ n : ℕ in Filter.atTop,
      c' * Real.log (Real.log (n : ℝ)) ≤ (powTwoRepFun {p : ℕ | p.Prime} n : ℝ)) ∧
    (0 : EReal) < Filter.limsup
      (fun n : ℕ ↦ (((powTwoRepFun {p : ℕ | p.Prime} n : ℝ) /
        Real.log (Real.log (n : ℝ))) : EReal))
      Filter.atTop := by
  let a : ℕ → ℕ := fun i ↦ 2 ^ (Nat.nth Nat.Prime i)
  let ℓ : ℕ → ℕ := fun _ ↦ 1
  have ha : StrictMono a := fun i j hij ↦
    Nat.pow_lt_pow_right one_lt_two (Nat.nth_strictMono Nat.infinite_setOfPred_prime hij)
  have ha_pos : ∀ i : ℕ, 1 ≤ a i := fun _ ↦ Nat.one_le_two_pow
  have hA_inf : ∃ᶠ m : ℕ in Filter.atTop,
      (Real.log (m : ℝ)) ^ (1 / 2 : ℝ) < (seqCount a (m : ℝ) : ℝ) := by
    rw [Filter.frequently_atTop]
    intro N
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let B₀ : ℕ := ⌈(4 / Real.sqrt (Real.log 2)) ^ (4 : ℕ)⌉₊ + 1
    let M : ℕ := max (max N 4) B₀
    let m : ℕ := 2 ^ M
    have hm_ge_N : N ≤ m :=
      (le_max_left _ _).trans ((le_max_left _ _).trans Nat.lt_two_pow_self.le)
    refine ⟨m, hm_ge_N, ?_⟩
    have hM4 : 4 ≤ M := (le_max_right N 4).trans (le_max_left _ _)
    have hM_B₀ : (4 / Real.sqrt (Real.log 2)) ^ (4 : ℕ) < (M : ℝ) := by
      have h1 : ⌈(4 / Real.sqrt (Real.log 2)) ^ (4 : ℕ)⌉₊ < M :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
    have hpi_le_seq : Nat.primeCounting M ≤ seqCount a (m : ℝ) := by
      by_cases hpi0 : Nat.primeCounting M = 0
      · simp [hpi0]
      · have hlt : Nat.primeCounting M - 1 < seqCount a (m : ℝ) := by
          rw [lt_seqCount_natCast_iff ha ha_pos]
          refine Nat.pow_le_pow_right (by decide : 0 < 2) ?_
          have hcount : Nat.primeCounting M - 1 < Nat.count Nat.Prime (M + 1) := by
            rw [← Nat.primeCounting', ← Nat.primeCounting_eq_primeCounting'_succ]
            omega
          have hnth_lt := Nat.nth_lt_of_lt_count hcount
          omega
        omega
    have hcheb : (M : ℝ) * Real.log 2 / Real.log (M : ℝ) ≤ (Nat.primeCounting M : ℝ) :=
      Chebyshev.pi_ge_of_four_le hM4
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hlogM_le : Real.log (M : ℝ) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
      have h := log_le_rpow_div_romanov (δ := 1 / 4) (u := (M : ℝ)) (by norm_num) hM_pos
      linarith
    have h4_lt_sqrt :
        4 * (M : ℝ) ^ (1 / 4 : ℝ) < Real.sqrt (Real.log 2) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      have hM_sqrt_gt : 4 / Real.sqrt (Real.log 2) < (M : ℝ) ^ (1 / 4 : ℝ) := by
        have h_pow : (4 / Real.sqrt (Real.log 2) : ℝ) < ((M : ℝ) ^ (1 / 4 : ℝ)) := by
          have h := Real.rpow_lt_rpow (by positivity) hM_B₀ (by norm_num : (0 : ℝ) < 1 / 4)
          rwa [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        exact h_pow
      have hmul := mul_lt_mul_of_pos_right hM_sqrt_gt (Real.rpow_pos_of_pos hM_pos (1 / 4 : ℝ))
      have h1 : (4 / Real.sqrt (Real.log 2)) * (M : ℝ) ^ (1 / 4 : ℝ) <
          (M : ℝ) ^ (1 / 2 : ℝ) := by
        refine hmul.trans_eq ?_
        rw [← Real.rpow_add hM_pos]; norm_num
      have h2 := mul_lt_mul_of_pos_left h1 (Real.sqrt_pos.mpr hlog2_pos)
      rwa [show Real.sqrt (Real.log 2) * ((4 / Real.sqrt (Real.log 2)) * (M : ℝ) ^ (1 / 4 : ℝ)) =
        4 * (M : ℝ) ^ (1 / 4 : ℝ) by field_simp [(Real.sqrt_pos.mpr hlog2_pos).ne']] at h2
    have hlogM_lt : Real.log (M : ℝ) < ((M : ℝ) * Real.log 2) ^ (1 / 2 : ℝ) := by
      calc Real.log (M : ℝ) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := hlogM_le
        _ < Real.sqrt (Real.log 2) * (M : ℝ) ^ (1 / 2 : ℝ) := h4_lt_sqrt
        _ = ((M : ℝ) * Real.log 2) ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow hM_pos.le hlog2_pos.le]
            simp only [← Real.sqrt_eq_rpow, mul_comm]
    have hlogm_eq : Real.log (m : ℝ) = (M : ℝ) * Real.log 2 := by
      change Real.log (((2 ^ M : ℕ) : ℝ)) = (M : ℝ) * Real.log 2
      push_cast; exact Real.log_pow 2 M
    have hsqrt_lt_cheb : ((M : ℝ) * Real.log 2) ^ (1 / 2 : ℝ) <
        (M : ℝ) * Real.log 2 / Real.log (M : ℝ) := by
      rw [lt_div_iff₀ hlogM_pos]
      have hsq : ((M : ℝ) * Real.log 2) ^ (1 / 2 : ℝ) * ((M : ℝ) * Real.log 2) ^ (1 / 2 : ℝ) =
          (M : ℝ) * Real.log 2 := by
        rw [← Real.rpow_add (mul_pos hM_pos hlog2_pos),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      calc ((M : ℝ) * Real.log 2) ^ (1 / 2 : ℝ) * Real.log (M : ℝ)
          < ((M : ℝ) * Real.log 2) ^ (1 / 2 : ℝ) * ((M : ℝ) * Real.log 2) ^ (1 / 2 : ℝ) :=
            mul_lt_mul_of_pos_left hlogM_lt (Real.rpow_pos_of_pos (mul_pos hM_pos hlog2_pos) _)
        _ = (M : ℝ) * Real.log 2 := hsq
    rw [hlogm_eq]
    exact hsqrt_lt_cheb.trans_le (hcheb.trans (Nat.cast_le.mpr hpi_le_seq))
  have hℓ_bound : ∀ᶠ m : ℕ in Filter.atTop, (ℓ m : ℝ) < 0.9 * Real.log (Real.log (m : ℝ)) := by
    filter_upwards [Filter.eventually_gt_atTop ⌈Real.exp (Real.exp 2)⌉₊] with m hm
    have hm_e2 : Real.exp (Real.exp 2) < (m : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hm)
    have hlogm : Real.exp 2 < Real.log (m : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hm_e2; rwa [Real.log_exp] at this
    have hloglogm : 2 < Real.log (Real.log (m : ℝ)) := by
      have := Real.log_lt_log (Real.exp_pos 2) hlogm; rwa [Real.log_exp] at this
    dsimp [ℓ]; norm_num; linarith
  have hcor := corollary_cor1 (ℓ := ℓ) (by norm_num : (0 : ℝ) < 1 / 2) ha ha_pos (fun _ ↦ le_rfl)
    (fun i ↦ Nat.coprime_one_left (a i)) hA_inf hℓ_bound
  have heq : ∀ n : ℕ, extRepFun a ℓ n = powTwoRepFun {p : ℕ | p.Prime} n := fun n ↦ by
    have hrange : Set.range a = (2 ^ ·) '' {p : ℕ | p.Prime} := by
      ext k
      simp only [a, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨Nat.nth Nat.Prime i, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Nat.count Nat.Prime p, by rw [Nat.nth_count hp]⟩
    have hpos_P : ∀ p ∈ ({p : ℕ | p.Prime} : Set ℕ), 1 ≤ p := fun _ hp ↦ hp.one_le
    rw [extRepFun_const_one, addRepFun_eq_addSetRepFun_range ha ha_pos, hrange,
      powTwoRepFun_eq_addSetRepFun_image hpos_P]
  simpa only [heq] using hcor

end Romanov

end Papers.arxiv_2204_12287
