module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Della Noce, Paul-Henry Cournède,
   "Analysis of the dynamics induced by a competition index in a heterogeneous population of
   plants: from an individual-based model to a macroscopic model", arXiv:2207.01748,
   https://arxiv.org/abs/2207.01748. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_01748.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Approximation of the Mean-Field Flow and Source Discrepancy Witnesses

Formalization of Section 3.4 (`schneider_article.tex`, lines 1032–1255, Eqs. (57)–(70)) of Della
Noce and Cournède (`arXiv:2207.01748`), together with compiling mathematical counterexamples for
the source formula and proof discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2207_01748.piecewiseCompetitionIntegral` and
  `Papers.arxiv_2207_01748.piecewiseCompetitionIntegral_eq` — exact evaluation (Eq. (70)) of the
  exponentially weighted piecewise-constant competition potential integral (Eq. (57)), together
  with Gompertz comparison bounds `approxMeanFieldFlow_gompertz_bounds`.
* `Papers.arxiv_2207_01748.multiIndexSet`, `Papers.arxiv_2207_01748.card_multiIndexSet`, and
  `Papers.arxiv_2207_01748.card_multiIndexSet_eq_sum` — the multi-index set `A^k_d` (Eq. (62))
  and its cardinality `n(k, d) = ∑_{ℓ=0}^d (k + ℓ - 1 choose k - 1) = (k + d choose d)` (Eq. (63)).
* `Papers.arxiv_2207_01748.polyFeature`, `Papers.arxiv_2207_01748.initialSpatialFeature`,
  `Papers.arxiv_2207_01748.stepSpatialFeature`, and
  `Papers.arxiv_2207_01748.clampedPotentialPredictor` — polynomial feature families `q^k_d`,
  `f^3_d` (Eq. (60)), `f^5_d` (Eq. (69)), and clamped `[0, 1]` predictors (Eq. (66)).
* `Papers.arxiv_2207_01748.erratum_eq2_counterexample`,
  `Papers.arxiv_2207_01748.erratum_kx_counterexample`,
  `Papers.arxiv_2207_01748.erratum_alphaS_counterexample`,
  `Papers.arxiv_2207_01748.erratum_eq71_prefactor_counterexample`, and
  `Papers.arxiv_2207_01748.erratum_product_coupling_counterexample` — explicit counterexamples on
  genuine model parameters to the source formula and proof discrepancies in `arXiv:2207.01748v1`.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Papers.arxiv_2207_01748

noncomputable section

/-! ### Section 3.4: Piecewise-constant competition potential and flow approximation -/

/-- Piecewise-constant integrated competition potential `Ĉ_∞(t, s, θ)` over a time grid
`t₀ ≤ t₁ ≤ ... ≤ t_M` (`schneider_article.tex`, Eq. (57)). -/
@[nolint defsWithUnderscore]
noncomputable def piecewiseCompetitionIntegral {M : ℕ} (tGrid : Fin (M + 1) → ℝ)
    (cCoeff : Fin M → ℝ) (γ t : ℝ) : ℝ :=
  γ * ∑ k : Fin M, ∫ τ in (0 : ℝ)..t,
    Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ cCoeff k) τ *
      Real.exp (γ * (τ - t))

/-- Approximated mean-field characteristic flow `ŝ_∞(t, s, θ)` associated with a piecewise-constant
competition potential (`schneider_article.tex`, Eq. (57)). -/
@[nolint defsWithUnderscore]
noncomputable def approxMeanFieldFlow {M : ℕ} (sₘ S γ s : ℝ) (tGrid : Fin (M + 1) → ℝ)
    (cCoeff : Fin M → ℝ) (t : ℝ) : ℝ :=
  sₘ * (s / sₘ) ^ Real.exp (-γ * t) *
    (S / sₘ) ^ (1 - Real.exp (-γ * t) - piecewiseCompetitionIntegral tGrid cCoeff γ t)

private lemma ae_notMem_triple (a b t : ℝ) :
    ∀ᵐ τ ∂(volume : Measure ℝ), τ ∉ ({a, b, t} : Set ℝ) := by
  rw [MeasureTheory.ae_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_not]
  exact (Set.toFinite ({a, b, t} : Set ℝ)).measure_zero volume

private lemma integral_indicator_Ico_exp {a b t γ : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    γ * ∫ τ in (0 : ℝ)..t,
        Set.indicator (Ico a b) (fun _ ↦ (1 : ℝ)) τ * Real.exp (γ * (τ - t)) =
      (if a ≤ t ∧ t < b then 1 - Real.exp (γ * (a - t)) else 0) +
        (if b ≤ t then Real.exp (γ * (b - t)) - Real.exp (γ * (a - t)) else 0) := by
  have hint_ftc : ∀ u v : ℝ,
      γ * ∫ τ in u..v, Real.exp (γ * (τ - t)) =
        Real.exp (γ * (v - t)) - Real.exp (γ * (u - t)) := by
    intro u v
    have hd : ∀ τ ∈ uIcc u v,
        HasDerivAt (fun x ↦ Real.exp (γ * (x - t))) (γ * Real.exp (γ * (τ - t))) τ := by
      intro τ _
      have hlin : HasDerivAt (fun x ↦ γ * (x - t)) γ τ := by
        simpa using ((hasDerivAt_id τ).sub_const t).const_mul γ
      have hmul_comm : Real.exp (γ * (τ - t)) * γ = γ * Real.exp (γ * (τ - t)) := mul_comm _ _
      rw [← hmul_comm]
      exact (Real.hasDerivAt_exp (γ * (τ - t))).comp τ hlin
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun τ ↦ γ * Real.exp (γ * (τ - t))).intervalIntegrable u v)
    rw [intervalIntegral.integral_const_mul] at hres
    exact hres
  have hrew_integrand :
      (fun τ ↦ Set.indicator (Ico a b) (fun _ ↦ (1 : ℝ)) τ * Real.exp (γ * (τ - t))) =
        Set.indicator (Ico a b) (fun τ ↦ Real.exp (γ * (τ - t))) := by
    ext τ
    by_cases hτ : τ ∈ Ico a b <;> simp [hτ]
  rw [hrew_integrand, intervalIntegral.integral_of_le ht,
    MeasureTheory.setIntegral_indicator measurableSet_Ico]
  by_cases hta : t < a
  · have hinter : Ioc 0 t ∩ Ico a b = ∅ := by
      ext τ
      simp only [mem_inter_iff, mem_Ioc, mem_Ico, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
      linarith
    rw [hinter, MeasureTheory.setIntegral_empty, mul_zero]
    have h1 : ¬ (a ≤ t ∧ t < b) := fun h ↦ not_le_of_gt hta h.1
    have h2 : ¬ b ≤ t := fun h ↦ not_le_of_gt hta (hab.trans h)
    simp [h1, h2]
  · push Not at hta
    by_cases htb : t < b
    · have hae : Ioc 0 t ∩ Ico a b =ᵐ[volume] Ioc a t := by
        filter_upwards [ae_notMem_triple a b t] with τ hτ
        simp only [mem_singleton_iff, mem_insert_iff, not_or] at hτ
        rcases hτ with ⟨hne_a, _, _⟩
        simp only [mem_inter_iff, mem_Ioc, mem_Ico]
        constructor
        · rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
          exact ⟨lt_of_le_of_ne h3 (Ne.symm hne_a), h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨ha.trans_lt h1, h2⟩, ⟨h1.le, h2.trans_lt htb⟩⟩
      rw [MeasureTheory.setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hta,
        hint_ftc a t]
      simp [hta, htb, not_le_of_gt htb, sub_self]
    · push Not at htb
      have hae : Ioc 0 t ∩ Ico a b =ᵐ[volume] Ioc a b := by
        filter_upwards [ae_notMem_triple a b t] with τ hτ
        simp only [mem_singleton_iff, mem_insert_iff, not_or] at hτ
        rcases hτ with ⟨hne_a, hne_b, _⟩
        simp only [mem_inter_iff, mem_Ioc, mem_Ico]
        constructor
        · rintro ⟨⟨_, _⟩, ⟨h3, h4⟩⟩
          exact ⟨lt_of_le_of_ne h3 (Ne.symm hne_a), h4.le⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨ha.trans_lt h1, h2.trans htb⟩, ⟨h1.le, lt_of_le_of_ne h2 hne_b⟩⟩
      rw [MeasureTheory.setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hab,
        hint_ftc a b]
      simp [htb, not_lt_of_ge htb]

/-- **Equation (70) (`schneider_article.tex:1249-1252`)**: closed-form evaluation of the
piecewise-constant competition integral `Ĉ_∞(t, s, θ)` over a grid `0 = t₀ ≤ t₁ ≤ ... ≤ t_M`. -/
theorem piecewiseCompetitionIntegral_eq {M : ℕ} {tGrid : Fin (M + 1) → ℝ}
    (ht0 : tGrid 0 = 0) (hmono : Monotone tGrid) (cCoeff : Fin M → ℝ)
    {γ t : ℝ} (ht : 0 ≤ t) :
    piecewiseCompetitionIntegral tGrid cCoeff γ t =
      ∑ k : Fin M, cCoeff k *
        ((if tGrid k.castSucc ≤ t ∧ t < tGrid k.succ then 1 - Real.exp (γ * (tGrid k.castSucc - t))
          else 0) +
         (if tGrid k.succ ≤ t then
            Real.exp (γ * (tGrid k.succ - t)) - Real.exp (γ * (tGrid k.castSucc - t))
          else 0)) := by
  dsimp [piecewiseCompetitionIntegral]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hab : tGrid k.castSucc ≤ tGrid k.succ := hmono (Fin.castSucc_le_succ k)
  have ha : 0 ≤ tGrid k.castSucc := by
    rw [← ht0]
    exact hmono (Fin.zero_le _)
  have hmul_ind :
      (fun τ ↦ Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ cCoeff k) τ *
        Real.exp (γ * (τ - t))) =
      fun τ ↦ cCoeff k *
        (Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ (1 : ℝ)) τ *
          Real.exp (γ * (τ - t))) := by
    ext τ
    by_cases hτ : τ ∈ Ico (tGrid k.castSucc) (tGrid k.succ) <;> simp [hτ]
  rw [hmul_ind, intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm γ (cCoeff k), mul_assoc,
    integral_indicator_Ico_exp hab ha ht]

/-- If `0 ≤ C_k ≤ 1` for every time cell `k`, then `0 ≤ Ĉ_∞(t, s, θ) ≤ 1 - e^{-γ t}` for all
`t ≥ 0` and `γ > 0`, and `ŝ_∞(t, s, θ)` satisfies the Gompertz comparison bounds. -/
theorem approxMeanFieldFlow_gompertz_bounds {M : ℕ} {sₘ S γ s : ℝ}
    (hsₘ : 0 < sₘ) (hS : sₘ ≤ S) (hs : 0 < s) (hγ : 0 < γ)
    {tGrid : Fin (M + 1) → ℝ} (hmono : Monotone tGrid)
    {cCoeff : Fin M → ℝ} (hc0 : ∀ k, 0 ≤ cCoeff k) (hc1 : ∀ k, cCoeff k ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ piecewiseCompetitionIntegral tGrid cCoeff γ t ∧
      piecewiseCompetitionIntegral tGrid cCoeff γ t ≤ 1 - Real.exp (-γ * t) ∧
      gompertzSol sₘ sₘ γ s t ≤ approxMeanFieldFlow sₘ S γ s tGrid cCoeff t ∧
      approxMeanFieldFlow sₘ S γ s tGrid cCoeff t ≤ gompertzSol sₘ S γ s t := by
  have hint_cell_int : ∀ (k : Fin M) (c : ℝ),
      IntervalIntegrable
        (fun τ ↦ Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ c) τ *
          Real.exp (γ * (τ - t))) volume 0 t := by
    intro k c
    have h1 : IntegrableOn
        (Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ : ℝ ↦ c))
        (uIcc 0 t) volume :=
      (integrableOn_const (C := c) (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ico
    exact (h1.mul_continuousOn (by fun_prop) isCompact_uIcc).intervalIntegrable
  have hc_int0 : 0 ≤ piecewiseCompetitionIntegral tGrid cCoeff γ t := by
    dsimp [piecewiseCompetitionIntegral]
    refine mul_nonneg hγ.le (Finset.sum_nonneg fun k _ ↦ ?_)
    refine intervalIntegral.integral_nonneg ht fun τ _ ↦ ?_
    refine mul_nonneg ?_ (Real.exp_pos _).le
    by_cases hτ : τ ∈ Ico (tGrid k.castSucc) (tGrid k.succ) <;> simp [hτ, hc0 k]
  have hc_int1 : piecewiseCompetitionIntegral tGrid cCoeff γ t ≤ 1 - Real.exp (-γ * t) := by
    have hsum_le :
        ∑ k : Fin M, ∫ τ in (0 : ℝ)..t,
          Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ cCoeff k) τ *
            Real.exp (γ * (τ - t)) ≤
        ∑ k : Fin M, ∫ τ in (0 : ℝ)..t,
          Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ (1 : ℝ)) τ *
            Real.exp (γ * (τ - t)) := by
      refine Finset.sum_le_sum fun k _ ↦
        intervalIntegral.integral_mono_on ht (hint_cell_int k _) (hint_cell_int k _) fun τ _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      by_cases hτ : τ ∈ Ico (tGrid k.castSucc) (tGrid k.succ) <;> simp [hτ, hc1 k]
    have hsum_int : ∀ S' : Finset (Fin M),
        IntegrableOn
          (fun τ ↦ ∑ k ∈ S',
            Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ (1 : ℝ)) τ *
              Real.exp (γ * (τ - t)))
          (Ioc 0 t) volume ∧
        ∑ k ∈ S', ∫ τ in Ioc 0 t,
          Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ (1 : ℝ)) τ *
            Real.exp (γ * (τ - t)) =
        ∫ τ in Ioc 0 t, ∑ k ∈ S',
          Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ (1 : ℝ)) τ *
            Real.exp (γ * (τ - t)) := by
      intro S'
      classical
      refine Finset.induction_on S' ⟨by simp, by simp⟩ fun k S'' hk ⟨ih_int, ih_eq⟩ ↦ ?_
      simp only [Finset.sum_insert hk]
      refine ⟨(hint_cell_int k 1).1.add ih_int, ?_⟩
      rw [ih_eq, ← MeasureTheory.integral_add (hint_cell_int k 1).1 ih_int]
    have hdisj_sum :
        (∑ k : Fin M, ∫ τ in (0 : ℝ)..t,
          Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ (1 : ℝ)) τ *
            Real.exp (γ * (τ - t))) ≤
        ∫ τ in (0 : ℝ)..t, Real.exp (γ * (τ - t)) := by
      simp_rw [intervalIntegral.integral_of_le ht]
      rw [(hsum_int Finset.univ).2]
      refine MeasureTheory.setIntegral_mono_on
        (hsum_int Finset.univ).1
        ((by fun_prop : Continuous fun τ ↦ Real.exp (γ * (τ - t))).integrableOn_Ioc)
        measurableSet_Ioc fun τ _ ↦ ?_
      have hsum_ind :
          (∑ k : Fin M,
            Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ (1 : ℝ)) τ) ≤ 1 := by
        by_cases hex : ∃ k : Fin M, τ ∈ Ico (tGrid k.castSucc) (tGrid k.succ)
        · obtain ⟨k₀, hk₀⟩ := hex
          rw [Finset.sum_eq_single k₀]
          · simp [hk₀]
          · intro k _ hne
            have hnot : τ ∉ Ico (tGrid k.castSucc) (tGrid k.succ) := by
              intro hk
              rcases lt_trichotomy k k₀ with hlt | rfl | hgt
              · have hle : tGrid k.succ ≤ tGrid k₀.castSucc :=
                  hmono (Fin.succ_le_castSucc_iff.mpr hlt)
                linarith [hk.2, hk₀.1]
              · exact hne rfl
              · have hle : tGrid k₀.succ ≤ tGrid k.castSucc :=
                  hmono (Fin.succ_le_castSucc_iff.mpr hgt)
                linarith [hk₀.2, hk.1]
            simp [hnot]
          · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
        · push Not at hex
          simp [hex]
      calc ∑ k : Fin M,
            Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ (1 : ℝ)) τ *
              Real.exp (γ * (τ - t))
          = (∑ k : Fin M,
              Set.indicator (Ico (tGrid k.castSucc) (tGrid k.succ)) (fun _ ↦ (1 : ℝ)) τ) *
              Real.exp (γ * (τ - t)) := by rw [Finset.sum_mul]
        _ ≤ 1 * Real.exp (γ * (τ - t)) :=
            mul_le_mul_of_nonneg_right hsum_ind (Real.exp_pos _).le
        _ = Real.exp (γ * (τ - t)) := one_mul _
    have hftc : γ * ∫ τ in (0 : ℝ)..t, Real.exp (γ * (τ - t)) = 1 - Real.exp (-γ * t) := by
      have hd : ∀ τ ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun x ↦ Real.exp (γ * (x - t))) (γ * Real.exp (γ * (τ - t))) τ := by
        intro τ _
        have hlin : HasDerivAt (fun x ↦ γ * (x - t)) γ τ := by
          simpa using ((hasDerivAt_id τ).sub_const t).const_mul γ
        have hmul_comm : Real.exp (γ * (τ - t)) * γ = γ * Real.exp (γ * (τ - t)) := mul_comm _ _
        rw [← hmul_comm]
        exact (Real.hasDerivAt_exp (γ * (τ - t))).comp τ hlin
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun τ ↦ γ * Real.exp (γ * (τ - t))).intervalIntegrable 0 t)
      simpa [sub_self, zero_sub] using hres
    dsimp [piecewiseCompetitionIntegral]
    calc γ * ∑ k : Fin M, _ ≤ γ * ∑ k : Fin M, _ := mul_le_mul_of_nonneg_left hsum_le hγ.le
      _ ≤ γ * ∫ τ in (0 : ℝ)..t, Real.exp (γ * (τ - t)) :=
          mul_le_mul_of_nonneg_left hdisj_sum hγ.le
      _ = 1 - Real.exp (-γ * t) := hftc
  refine ⟨hc_int0, hc_int1, ?_, ?_⟩
  · rw [gompertzSol_def]
    dsimp [approxMeanFieldFlow]
    rw [div_self hsₘ.ne', Real.one_rpow, mul_one]
    have hbase_pos : 0 < sₘ * (s / sₘ) ^ Real.exp (-γ * t) :=
      mul_pos hsₘ (Real.rpow_pos_of_pos (div_pos hs hsₘ) _)
    have hS_ge1 : 1 ≤ S / sₘ := (one_le_div hsₘ).mpr hS
    have hexp_nonneg :
        0 ≤ 1 - Real.exp (-γ * t) - piecewiseCompetitionIntegral tGrid cCoeff γ t := by
      linarith
    have hrpow_ge1 : 1 ≤ (S / sₘ) ^
        (1 - Real.exp (-γ * t) - piecewiseCompetitionIntegral tGrid cCoeff γ t) :=
      Real.one_le_rpow hS_ge1 hexp_nonneg
    nlinarith
  · rw [gompertzSol_def]
    dsimp [approxMeanFieldFlow]
    have hbase_pos : 0 < sₘ * (s / sₘ) ^ Real.exp (-γ * t) :=
      mul_pos hsₘ (Real.rpow_pos_of_pos (div_pos hs hsₘ) _)
    have hS_ge1 : 1 ≤ S / sₘ := (one_le_div hsₘ).mpr hS
    have hrpow_le : (S / sₘ) ^
        (1 - Real.exp (-γ * t) - piecewiseCompetitionIntegral tGrid cCoeff γ t) ≤
        (S / sₘ) ^ (1 - Real.exp (-γ * t)) :=
      Real.rpow_le_rpow_of_exponent_le hS_ge1 (by linarith)
    exact mul_le_mul_of_nonneg_left hrpow_le hbase_pos.le

/-! ### Multi-index sets `A^k_d`, polynomial feature maps, and clamped predictors -/

/-- Multi-index set `A^k_d = {α ∈ ℕ^k | α₁ + ... + α_k ≤ d}` (`schneider_article.tex`, Eq. (62)). -/
@[nolint defsWithUnderscore]
def multiIndexSet (k d : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (d + 1)).filter (fun α ↦ ∑ i : Fin k, α i ≤ d)

lemma mem_multiIndexSet_iff {k d : ℕ} {α : Fin k → ℕ} :
    α ∈ multiIndexSet k d ↔ ∑ i : Fin k, α i ≤ d := by
  simp only [multiIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum)

private lemma sum_range_choose_diag (k d : ℕ) :
    ∑ l ∈ Finset.range (d + 1), Nat.choose (k + l) l = Nat.choose (k + 1 + d) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + (d + 1) = (k + d) + 1 := by omega
    have h2 : k + 1 + (d + 1) = (k + d + 1) + 1 := by omega
    have h3 : k + 1 + d = k + d + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (k + d + 1) d, h3]

/-- Exact cardinality `Card(A^k_d) = (k + d choose d)` for all `k, d ∈ ℕ`. -/
theorem card_multiIndexSet (k d : ℕ) :
    (multiIndexSet k d).card = Nat.choose (k + d) d := by
  induction k generalizing d with
  | zero =>
    have hsub : multiIndexSet 0 d = {Fin.elim0} := by
      ext α
      simp only [mem_multiIndexSet_iff, Finset.univ_eq_empty, Finset.sum_empty, zero_le,
        Finset.mem_singleton, true_iff]
      exact Subsingleton.elim α Fin.elim0
    simp [hsub]
  | succ k ih =>
    have hbij : (multiIndexSet (k + 1) d).card =
        ∑ m ∈ Finset.range (d + 1), (multiIndexSet k (d - m)).card := by
      have hdecomp : multiIndexSet (k + 1) d =
          (Finset.range (d + 1)).biUnion (fun m ↦
            (multiIndexSet k (d - m)).image (fun β ↦ Fin.cons m β)) := by
        ext α
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        rw [mem_multiIndexSet_iff]
        constructor
        · intro hsum
          rw [Fin.sum_univ_succ] at hsum
          refine ⟨α 0, Nat.lt_succ_of_le (by omega), Fin.tail α, ?_, Fin.cons_self_tail α⟩
          rw [mem_multiIndexSet_iff]
          change ∑ i : Fin k, α (Fin.succ i) ≤ d - α 0
          omega
        · rintro ⟨m, _, β, hβ, rfl⟩
          rw [mem_multiIndexSet_iff] at hβ
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
      rw [hdecomp, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun m _ ↦ Finset.card_image_of_injective _ ?_
        intro β₁ β₂ hcons
        refine funext fun i ↦ ?_
        have hi := congrFun hcons (Fin.succ i)
        simpa using hi
      · intro m₁ _ m₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        rintro _ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨β₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨β₂, _, hcons⟩
        have h0 := congrFun hcons 0
        simp only [Fin.cons_zero] at h0
        exact hne h0.symm
    rw [hbij]
    simp_rw [ih]
    have hrev :
        ∑ m ∈ Finset.range (d + 1), Nat.choose (k + (d - m)) (d - m) =
        ∑ l ∈ Finset.range (d + 1), Nat.choose (k + l) l := by
      refine Finset.sum_bij (fun m _ ↦ d - m) ?_ ?_ ?_ ?_
      · intro m hm
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
      · intro m₁ hm₁ m₂ hm₂ heq
        have := Finset.mem_range.mp hm₁
        have := Finset.mem_range.mp hm₂
        omega
      · intro l hl
        have := Finset.mem_range.mp hl
        refine ⟨d - l, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrev, sum_range_choose_diag]

/-- **Equation (63) (`schneider_article.tex:1136`)**: for `k ≥ 1`,
`Card(A^k_d) = ∑_{ℓ=0}^d (k + ℓ - 1 choose k - 1) = n(k, d)`. -/
theorem card_multiIndexSet_eq_sum {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    (multiIndexSet k d).card =
      ∑ l ∈ Finset.range (d + 1), Nat.choose (k + l - 1) (k - 1) := by
  rw [card_multiIndexSet]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one]
  simp only [Nat.add_sub_cancel]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : m + 1 + (d + 1) = (m + d + 1) + 1 := by omega
    have h2 : m + d + 1 + 1 - 1 = m + d + 1 := by omega
    have h3 : m + d + 1 - m = d + 1 := by omega
    have hsymm : (m + d + 1).choose (d + 1) = (m + d + 1).choose m := by
      simpa [h3] using Nat.choose_symm (by omega : m ≤ m + d + 1)
    have h4 : m + d + 1 = m + 1 + d := by omega
    rw [h1, h2, Nat.choose_succ_succ (m + d + 1) d, hsymm, h4]

/-- Polynomial feature vector `q^k_d(x) = (x₁^{α₁} ... x_k^{α_k})_{α ∈ A^k_d}` (`Eq. (62)`). -/
@[nolint defsWithUnderscore]
def polyFeature (k d : ℕ) (x : Fin k → ℝ) (α : multiIndexSet k d) : ℝ :=
  ∏ i : Fin k, x i ^ (α.1 i)

/-- Spatial-size feature map `f^3_d(s, x, y)` for the initial competition potential (`Eq. (60)`). -/
@[nolint defsWithUnderscore]
noncomputable def initialSpatialFeature (sₘ σₓ μₓ μᵧ Lₓ Lᵧ : ℝ) (d : ℕ)
    (s x y : ℝ) (α : multiIndexSet 3 d) : ℝ :=
  polyFeature 3 d ![Real.log (s / sₘ), Real.arctan ((x - μₓ) / Lₓ), Real.arctan ((y - μᵧ) / Lᵧ)] α /
    (1 + ((x - μₓ) ^ 2 + (y - μᵧ) ^ 2) / σₓ ^ 2)

/-- Full trait feature map `f^5_d(s, x, y, S, γ)` for subsequent time steps (`Eq. (69)`). -/
@[nolint defsWithUnderscore]
noncomputable def stepSpatialFeature (sₘ σₓ μₓ μᵧ Lₓ Lᵧ Δt : ℝ) (d : ℕ)
    (s x y S γ : ℝ) (α : multiIndexSet 5 d) : ℝ :=
  polyFeature 5 d
    ![Real.log (s / sₘ), Real.arctan ((x - μₓ) / Lₓ), Real.arctan ((y - μᵧ) / Lᵧ),
      Real.log (S / sₘ), Real.exp (-γ * Δt)] α /
    (1 + ((x - μₓ) ^ 2 + (y - μᵧ) ^ 2) / σₓ ^ 2)

/-- Projection `p_{[0, 1]}(x) = max(min(1, x), 0)` onto `[0, 1]` (`Eq. (66)`). -/
@[nolint defsWithUnderscore]
def clampUnit (x : ℝ) : ℝ :=
  max (min 1 x) 0

/-- Clamped polynomial competition predictor `Ĉ = p_{[0, 1]}(β · f)` (`Eq. (66)`). -/
@[nolint defsWithUnderscore]
def clampedPotentialPredictor {ι : Type*} [Fintype ι] (β f : ι → ℝ) : ℝ :=
  clampUnit (∑ i : ι, β i * f i)

theorem clampedPotentialPredictor_mem_Icc {ι : Type*} [Fintype ι] (β f : ι → ℝ) :
    0 ≤ clampedPotentialPredictor β f ∧ clampedPotentialPredictor β f ≤ 1 := by
  dsimp [clampedPotentialPredictor, clampUnit]
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  exact min_le_left _ _

/-! ### Compiling counterexamples for `README.md#formalization-notes` -/

/-- **Erratum 1 counterexample (`arXiv:2207.01748v1`, Section 2.1, Eq. (2), line 147)**:
the printed formula `S (s⁰ / sₘ)^{e^{-γ t}}` fails the initial condition `s(0) = s⁰` whenever
`S ≠ sₘ` and `s⁰ > 0` (e.g., `sₘ = 1, S = 2, γ = 1, s⁰ = 2, t = 0`), whereas `gompertzSol`
satisfies `gompertzSol 1 2 1 2 0 = 2`. -/
theorem erratum_eq2_counterexample :
    (2 : ℝ) * ((2 : ℝ) / 1) ^ Real.exp (-(1 : ℝ) * 0) ≠ 2 ∧
      gompertzSol 1 2 1 2 0 = 2 := by
  constructor
  · norm_num
  · exact gompertzSol_zero zero_lt_one (by norm_num) (by norm_num)

/-- **Erratum 2 counterexample (`arXiv:2207.01748v1`, Section 3.3 lines 954–956 and Appendix A.1
Eq. (87), lines 1626–1629)**: for `μ₁ = μ₂ = δ_{(1, 0)}` and `x₁ = (1, 0)`, the left-hand
side `∫ ‖x'₁ + x'₂ - 2 x₁‖² dπ₀ˣ` equals `0`, while the printed right-hand side without `+ 4 ‖x₁‖²`
equals `-4 < 0` (and cannot equal `kˣ(...)² ≥ 0`). Including `+ 4 ‖x₁‖²` restores validity. -/
theorem erratum_kx_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    ‖x₀ + x₀ - 2 • x₀‖ ^ 2 = 0 ∧
      2 * ‖x₀‖ ^ 2 + 2 * ‖x₀‖ ^ 2 - 4 * inner ℝ x₀ (x₀ + x₀) = -4 ∧
      ‖x₀ + x₀ - 2 • x₀‖ ^ 2 ≤
        2 * ‖x₀‖ ^ 2 + 2 * ‖x₀‖ ^ 2 - 4 * inner ℝ x₀ (x₀ + x₀) + 4 * ‖x₀‖ ^ 2 := by
  intro x₀
  have hnorm : ‖x₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x₀]
  have hinner : inner ℝ x₀ (x₀ + x₀) = 2 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  have hzero : x₀ + x₀ - 2 • x₀ = 0 := by
    rw [two_smul, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · simp [hzero]
  · linarith
  · simp [hzero]; linarith

/-- **Erratum 3 counterexample (`arXiv:2207.01748v1`, Section 3.3 Eq. (51), line 963 and
Appendix A.1 line 1640)**: with `sₘ = 1, Rₘ = 3, s₀ᵐᵃˣ = 2, Sₘ = 5 ∈ (sₘ, sₘ e^{Rₘ})` at
`t = 0, s = 2, S = 5, C = 1/2`, the partial derivative `|∂𝒮/∂S| = 1 / √5` strictly exceeds the
printed constant `α_S = s₀ᵐᵃˣ / Sₘ = 2 / 5`, whereas `1 / √5 ≤ 2 = s₀ᵐᵃˣ / sₘ` holds. -/
theorem erratum_alphaS_counterexample :
    let dS : ℝ := (1 / 2 : ℝ) * ((2 : ℝ) / 1) ^ Real.exp (-(1 : ℝ) * 0) *
      ((5 : ℝ) / 1) ^ ((1 / 2 : ℝ) - 1)
    (2 : ℝ) / 5 < |dS| ∧ |dS| ≤ (2 : ℝ) / 1 := by
  intro dS
  have hdS_pos : 0 < dS := by
    dsimp [dS]
    positivity
  have hdS_sq : dS ^ 2 = 1 / 5 := by
    dsimp [dS]
    have h1 : Real.exp (-(1 : ℝ) * 0) = 1 := by norm_num
    have h2 : ((2 : ℝ) / 1) ^ (1 : ℝ) = 2 := by norm_num
    rw [h1, h2]
    have hpow : (((5 : ℝ) / 1) ^ ((1 / 2 : ℝ) - 1)) ^ 2 = (5 : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc ((1 / 2 : ℝ) * 2 * ((5 : ℝ) / 1) ^ ((1 / 2 : ℝ) - 1)) ^ 2
        = (((5 : ℝ) / 1) ^ ((1 / 2 : ℝ) - 1)) ^ 2 := by ring
      _ = (5 : ℝ)⁻¹ := hpow
      _ = 1 / 5 := by norm_num
  rw [abs_of_pos hdS_pos]
  constructor
  · nlinarith [hdS_sq]
  · nlinarith [hdS_sq]

/-- **Erratum 4 counterexample (`arXiv:2207.01748v1`, Appendix A.1, Eqs. (71) and (73), lines
1413–1419 and 1441–1444)**: for `N = 2`, `sₘ = 1`, `Rₘ = 2`, `S = e`, `γ = 1` (so
`γ_N = 1 - 1 / (2 · 1 · 2) = 3 / 4`) and zero competition (`c = 0`), Proposition 2's ODE
`u'(t) = γ log(S/sₘ) - γ_N u(t)` has variation-of-constants competition exponent
`C_N(t) = γ ∫_0^t exp(γ_N (τ - t)) dτ = (4 / 3) (1 - exp(-3 t / 4))`, which strictly exceeds
`1` at `t = 2` (violating `C_N ∈ [-1, 1]` in Eq. (72)), whereas the paper's misprinted `γ_N`
prefactor gives `1 - exp(-3 t / 4) < 1` and fails Proposition 2's ODE. -/
theorem erratum_eq71_prefactor_counterexample :
    let γ : ℝ := 1
    let γN : ℝ := γ * (1 - Real.log (Real.exp 1 / 1) / (2 * ((2 : ℝ) - 1) * 2))
    let t : ℝ := 2
    let CN_printed : ℝ := γN * ∫ τ in (0 : ℝ)..t, Real.exp (γN * (τ - t))
    let CN_true : ℝ := γ * ∫ τ in (0 : ℝ)..t, Real.exp (γN * (τ - t))
    γN = 3 / 4 ∧ CN_printed < 1 ∧ 1 < CN_true := by
  intro γ γN t CN_printed CN_true
  have hγN : γN = 3 / 4 := by
    dsimp [γ, γN]
    rw [div_one, Real.log_exp]
    norm_num
  have hint : ∫ τ in (0 : ℝ)..t, Real.exp (γN * (τ - t)) =
      (1 - Real.exp (-γN * t)) / γN := by
    have hd : ∀ τ ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x ↦ Real.exp (γN * (x - t)) / γN) (Real.exp (γN * (τ - t))) τ := by
      intro τ _
      have hlin : HasDerivAt (fun x ↦ γN * (x - t)) γN τ := by
        simpa using ((hasDerivAt_id τ).sub_const t).const_mul γN
      have hexp := (Real.hasDerivAt_exp (γN * (τ - t))).comp τ hlin
      have hdiv := hexp.div_const γN
      have hne : γN ≠ 0 := by rw [hγN]; norm_num
      rwa [mul_div_cancel_right₀ _ hne] at hdiv
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun τ ↦ Real.exp (γN * (τ - t))).intervalIntegrable 0 t)
    rw [hres, sub_self, mul_zero, Real.exp_zero, zero_sub, mul_neg, sub_div, neg_mul]
  have hprint_eq : CN_printed = 1 - Real.exp (-γN * t) := by
    dsimp [CN_printed]
    rw [hint]
    have hne : γN ≠ 0 := by rw [hγN]; norm_num
    field_simp [hne]
  have htrue_eq : CN_true = (4 / 3 : ℝ) * (1 - Real.exp (-(3 / 2 : ℝ))) := by
    dsimp [CN_true]
    rw [hint, hγN]
    dsimp [γ, t]
    ring_nf
  have hexp_bound : Real.exp (-(3 / 2 : ℝ)) < 1 / 4 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 4
    have hpoly : ∑ i ∈ Finset.range 4, (3 / 2 : ℝ) ^ i / (Nat.factorial i : ℝ) = 67 / 16 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    have h4 : (4 : ℝ) < Real.exp (3 / 2 : ℝ) := by linarith
    rw [Real.exp_neg]
    exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by linarith)
  refine ⟨hγN, ?_, ?_⟩
  · rw [hprint_eq]
    linarith [Real.exp_pos (-γN * t)]
  · rw [htrue_eq]
    linarith

/-- **Erratum 5 counterexample (`arXiv:2207.01748v1`, Section 3.3, lines 867–875)**: for a
correlated initial distribution `μ₀ = (1/2) δ_{(1, 0, 4, 1)} + (1/2) δ_{(2, 0, 5, 1)}` on
`ℝ × ℝ² × ℝ × ℝ` (satisfying Eq. (42) with `sₘ = 1/2, s₀ᵐⁱⁿ = 3/4, s₀ᵐᵃˣ = 5/2, Sₘ = 3,
Rₘ = 3, γₘ = 2`), taking self-couplings `π_s, π_x, π_S, π_γ` of the four marginals and forming
their product `π₀ = π_s ⊗ π_x ⊗ π_S ⊗ π_γ` yields second marginal `μ₀ˢ ⊗ μ₀ˣ ⊗ μ₀ˢ ⊗ μ₀ᵞ ≠ μ₀`,
since `π₀.snd {(1, 0, 5, 1)} = 1 / 4 ≠ 0 = μ₀ {(1, 0, 5, 1)}`. -/
theorem erratum_product_coupling_counterexample :
    let z₁ : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ := (1, 0, 4, 1)
    let z₂ : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ := (2, 0, 5, 1)
    let z_bad : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ := (1, 0, 5, 1)
    let μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
      (1 / 2 : ENNReal) • Measure.dirac z₁ + (1 / 2 : ENNReal) • Measure.dirac z₂
    let πs : Measure (ℝ × ℝ) :=
      (1 / 2 : ENNReal) • Measure.dirac (1, 1) + (1 / 2 : ENNReal) • Measure.dirac (2, 2)
    let πx : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      Measure.dirac (0, 0)
    let πS : Measure (ℝ × ℝ) :=
      (1 / 2 : ENNReal) • Measure.dirac (4, 4) + (1 / 2 : ENNReal) • Measure.dirac (5, 5)
    let πγ : Measure (ℝ × ℝ) := Measure.dirac (1, 1)
    let π₀ : Measure ((ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ×
        (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :=
      (πs.prod (πx.prod (πS.prod πγ))).map (fun p : (ℝ × ℝ) ×
          ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × (ℝ × ℝ) × (ℝ × ℝ)) ↦
        ((p.1.1, p.2.1.1, p.2.2.1.1, p.2.2.2.1),
         (p.1.2, p.2.1.2, p.2.2.1.2, p.2.2.2.2)))
    πs.fst = μ₀.map (fun z ↦ z.1) ∧
      πs.snd = μ₀.map (fun z ↦ z.1) ∧
      πx.fst = μ₀.map (fun z ↦ z.2.1) ∧
      πx.snd = μ₀.map (fun z ↦ z.2.1) ∧
      πS.fst = μ₀.map (fun z ↦ z.2.2.1) ∧
      πS.snd = μ₀.map (fun z ↦ z.2.2.1) ∧
      πγ.fst = μ₀.map (fun z ↦ z.2.2.2) ∧
      πγ.snd = μ₀.map (fun z ↦ z.2.2.2) ∧
      π₀.snd {z_bad} = (1 / 4 : ENNReal) ∧
      μ₀ {z_bad} = 0 ∧
      π₀.snd ≠ μ₀ := by
  intro z₁ z₂ z_bad μ₀ πs πx πS πγ π₀
  have h12 : (1 : ℝ) ≠ 2 := by norm_num
  have hbad1 : z_bad ≠ z₁ := by
    intro h
    have := congrArg (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ z.2.2.1) h
    norm_num [z_bad, z₁] at this
  have hbad2 : z_bad ≠ z₂ := by
    intro h
    have := congrArg (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ z.1) h
    norm_num [z_bad, z₂] at this
  have hm_s : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ z.1) := by fun_prop
  have hm_x : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ z.2.1) := by fun_prop
  have hm_S : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ z.2.2.1) := by
    fun_prop
  have hm_g : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ z.2.2.2) := by
    fun_prop
  have hs_fst : πs.fst = μ₀.map (fun z ↦ z.1) := by
    dsimp [πs, μ₀]
    rw [Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst,
      Measure.map_add _ _ hm_s,
      Measure.map_smul _ hm_s.aemeasurable,
      Measure.map_smul _ hm_s.aemeasurable,
      Measure.map_dirac' hm_s, Measure.map_dirac' hm_s]
  have hs_snd : πs.snd = μ₀.map (fun z ↦ z.1) := by
    dsimp [πs, μ₀]
    rw [Measure.snd, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd,
      Measure.map_add _ _ hm_s,
      Measure.map_smul _ hm_s.aemeasurable,
      Measure.map_smul _ hm_s.aemeasurable,
      Measure.map_dirac' hm_s, Measure.map_dirac' hm_s]
  have hx_fst : πx.fst = μ₀.map (fun z ↦ z.2.1) := by
    dsimp [πx, μ₀]
    rw [Measure.fst, Measure.map_dirac' measurable_fst,
      Measure.map_add _ _ hm_x,
      Measure.map_smul _ hm_x.aemeasurable,
      Measure.map_smul _ hm_x.aemeasurable,
      Measure.map_dirac' hm_x, Measure.map_dirac' hm_x]
    dsimp [z₁, z₂]
    rw [← add_smul, one_div, ENNReal.inv_two_add_inv_two, one_smul]
  have hx_snd : πx.snd = μ₀.map (fun z ↦ z.2.1) := by
    dsimp [πx, μ₀]
    rw [Measure.snd, Measure.map_dirac' measurable_snd,
      Measure.map_add _ _ hm_x,
      Measure.map_smul _ hm_x.aemeasurable,
      Measure.map_smul _ hm_x.aemeasurable,
      Measure.map_dirac' hm_x, Measure.map_dirac' hm_x]
    dsimp [z₁, z₂]
    rw [← add_smul, one_div, ENNReal.inv_two_add_inv_two, one_smul]
  have hS_fst : πS.fst = μ₀.map (fun z ↦ z.2.2.1) := by
    dsimp [πS, μ₀]
    rw [Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst,
      Measure.map_add _ _ hm_S,
      Measure.map_smul _ hm_S.aemeasurable,
      Measure.map_smul _ hm_S.aemeasurable,
      Measure.map_dirac' hm_S, Measure.map_dirac' hm_S]
  have hS_snd : πS.snd = μ₀.map (fun z ↦ z.2.2.1) := by
    dsimp [πS, μ₀]
    rw [Measure.snd, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd,
      Measure.map_add _ _ hm_S,
      Measure.map_smul _ hm_S.aemeasurable,
      Measure.map_smul _ hm_S.aemeasurable,
      Measure.map_dirac' hm_S, Measure.map_dirac' hm_S]
  have hγ_fst : πγ.fst = μ₀.map (fun z ↦ z.2.2.2) := by
    dsimp [πγ, μ₀]
    rw [Measure.fst, Measure.map_dirac' measurable_fst,
      Measure.map_add _ _ hm_g,
      Measure.map_smul _ hm_g.aemeasurable,
      Measure.map_smul _ hm_g.aemeasurable,
      Measure.map_dirac' hm_g, Measure.map_dirac' hm_g]
    dsimp [z₁, z₂]
    rw [← add_smul, one_div, ENNReal.inv_two_add_inv_two, one_smul]
  have hγ_snd : πγ.snd = μ₀.map (fun z ↦ z.2.2.2) := by
    dsimp [πγ, μ₀]
    rw [Measure.snd, Measure.map_dirac' measurable_snd,
      Measure.map_add _ _ hm_g,
      Measure.map_smul _ hm_g.aemeasurable,
      Measure.map_smul _ hm_g.aemeasurable,
      Measure.map_dirac' hm_g, Measure.map_dirac' hm_g]
    dsimp [z₁, z₂]
    rw [← add_smul, one_div, ENNReal.inv_two_add_inv_two, one_smul]
  have : IsFiniteMeasure πs := ⟨by simp [πs]⟩
  have hπs_finite : SigmaFinite πs := inferInstance
  have hπx_finite : SigmaFinite πx := inferInstance
  have : IsFiniteMeasure πS := ⟨by simp [πS]⟩
  have hπS_finite : SigmaFinite πS := inferInstance
  have hπγ_finite : SigmaFinite πγ := inferInstance
  have hπSγ_finite : SigmaFinite (πS.prod πγ) := inferInstance
  have hπxSγ_finite : SigmaFinite (πx.prod (πS.prod πγ)) := inferInstance
  have hbad_meas : π₀.snd {z_bad} = (1 / 4 : ENNReal) := by
    have hm_map : Measurable (fun p : (ℝ × ℝ) ×
        ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × (ℝ × ℝ) × (ℝ × ℝ)) ↦
        ((p.1.1, p.2.1.1, p.2.2.1.1, p.2.2.2.1),
         (p.1.2, p.2.1.2, p.2.2.1.2, p.2.2.2.2))) := by fun_prop
    rw [Measure.snd, Measure.map_map measurable_snd hm_map,
      Measure.map_apply (measurable_snd.comp hm_map) (MeasurableSet.singleton z_bad)]
    have hpre : (Prod.snd ∘ fun p : (ℝ × ℝ) ×
        ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × (ℝ × ℝ) × (ℝ × ℝ)) ↦
        ((p.1.1, p.2.1.1, p.2.2.1.1, p.2.2.2.1),
         (p.1.2, p.2.1.2, p.2.2.1.2, p.2.2.2.2))) ⁻¹' {z_bad} =
        ((univ ×ˢ ({1} : Set ℝ)) ×ˢ ((univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2)))) ×ˢ
          ((univ ×ˢ ({5} : Set ℝ)) ×ˢ (univ ×ˢ ({1} : Set ℝ))))) := by
      ext ⟨⟨s1, s2⟩, ⟨x1, x2⟩, ⟨S1, S2⟩, ⟨g1, g2⟩⟩
      simp [z_bad]
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    have hps : πs (univ ×ˢ ({1} : Set ℝ)) = (1 / 2 : ENNReal) := by
      dsimp [πs]
      simp [Measure.dirac_apply' _ (MeasurableSet.univ.prod (MeasurableSet.singleton _)), h12.symm]
    have hpx : πx (univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := by
      dsimp [πx]
      simp [Measure.dirac_apply' _ (MeasurableSet.univ.prod (MeasurableSet.singleton _))]
    have hpS : πS (univ ×ˢ ({5} : Set ℝ)) = (1 / 2 : ENNReal) := by
      dsimp [πS]
      simp [Measure.dirac_apply' _ (MeasurableSet.univ.prod (MeasurableSet.singleton _))]
    have hpγ : πγ (univ ×ˢ ({1} : Set ℝ)) = 1 := by
      dsimp [πγ]
      simp [Measure.dirac_apply' _ (MeasurableSet.univ.prod (MeasurableSet.singleton _))]
    rw [hps, hpx, hpS, hpγ]
    simp only [one_div, mul_one, one_mul]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hμ₀_bad : μ₀ {z_bad} = 0 := by
    dsimp [μ₀]
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton z_bad), hbad1, hbad2]
  refine ⟨hs_fst, hs_snd, hx_fst, hx_snd, hS_fst, hS_snd, hγ_fst, hγ_snd, hbad_meas, hμ₀_bad, ?_⟩
  intro heq
  rw [heq, hμ₀_bad] at hbad_meas
  have hreal := congrArg ENNReal.toReal hbad_meas
  norm_num at hreal

end

end Papers.arxiv_2207_01748
