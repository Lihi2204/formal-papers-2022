/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma and Ajay K. Sharma,
   "Compact and order bounded sum of weighted differentiation composition operators",
   arXiv:2211.08845v1, https://arxiv.org/abs/2211.08845. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08845.CompactnessTheorems

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Order Boundedness of $S_{\vec{u},\tau}^n : X \to L^q(\mu)$ (Section 5, Theorem 3)

This module formalizes Section 5 (, lines 486–602) of Aakriti Sharma and Ajay K.
Sharma, *"Compact and order bounded sum of weighted differentiation composition operators"*
(`arXiv:2211.08845v1`), characterizing order boundedness of $S_{\vec{u},\tau}^n : X \to L^q(\mu)$
($0 < q < \infty$) under standard Lean axioms:

1. **Part (A) (`theorem_3A_hInfty`, `theorem_3A_growth`)**: equivalence of conditions
   `(i) ↔ (ii) ↔ (iii) ↔ (iv) ↔ (v)` for $X = H^\infty(\mathbb{D})$ ($\gamma = 0$) and
   $X = A^{-\alpha}(\mathbb{D})$ ($\alpha > 0$, $\gamma = \alpha$).
2. **Part (B) (`theorem_3B_bergman`, `theorem_3B_hardy`)**: equivalence of conditions
   `(i) ↔ (ii) ↔ (iii) ↔ (iv)` for $X = A_\alpha^p(\mathbb{D})$ ($0 < p < \infty$, $\alpha > -1$,
   $\gamma = (\alpha + 2)/p$) and $X = H^p(\mathbb{D})$ ($0 < p < \infty$, $\gamma = 1/p$).
3. **Weighted Bergman target specializations (`Y = A_\beta^q(\mathbb{D})`)**: specialization of
   Theorem 3 across all four domain spaces to $\mu = dA_\beta$
   (`Complex.normalizedWeightedDiskAreaMeasure β`, $\beta > -1$).

## Main declarations

* `Papers.arxiv_2211_08845.HasLqDiskUnweightedQuotientSum`
* `Papers.arxiv_2211_08845.HasLqDiskUnweightedQuotient`
* `Papers.arxiv_2211_08845.HasLqMoebiusTestSup`
* `Papers.arxiv_2211_08845.HasLqMonomialWeightedSup`
* `Papers.arxiv_2211_08845.theorem_3A_hInfty`
* `Papers.arxiv_2211_08845.theorem_3A_growth`
* `Papers.arxiv_2211_08845.theorem_3B_bergman`
* `Papers.arxiv_2211_08845.theorem_3B_hardy`
* `Papers.arxiv_2211_08845.theorem_3A_hInfty_bergmanTarget`
* `Papers.arxiv_2211_08845.theorem_3A_growth_bergmanTarget`
* `Papers.arxiv_2211_08845.theorem_3B_bergman_bergmanTarget`
* `Papers.arxiv_2211_08845.theorem_3B_hardy_bergmanTarget`

## Source correspondence

* `Sum_of_WCO.tex` (`arXiv:2211.08845v1`):
  - Section 5, Theorem 3 (, lines 488–602):
    - Part (A) (`(i)–(v)`): `theorem_3A_hInfty`, `theorem_3A_growth`.
    - Part (B) (`(i)–(iv)`): `theorem_3B_bergman`, `theorem_3B_hardy`.
    - Weighted Bergman target specializations: `theorem_3A_hInfty_bergmanTarget`,
      `theorem_3A_growth_bergmanTarget`, `theorem_3B_bergman_bergmanTarget`,
      `theorem_3B_hardy_bergmanTarget`.

## Formalization notes

* In Theorem 3(A)(ii)–(iii) (`Sum_of_WCO.tex:491–494`), the printed statement places an extraneous
  $\sup_{z \in \mathbb{D}}$ outside $Q_k(z) = |u_k(z)|/(1 - |\tau(z)|^2)^{k+\gamma}$, whereas
  the proof (`Sum_of_WCO.tex:519, 532, 551, 581, 589–590`) defines $Q_k$ as a function of
  $z \in \mathbb{D}$ without $\sup_{z \in \mathbb{D}}$. Moreover, for $\gamma = \alpha > 0$,
  condition `(v)` requires $\max(1, m^\gamma)$ (including $m = 0$, i.e. $|S_{\vec{u},\tau}^n(1)|
  \in L^q(\mu)$) because $0^\gamma = 0$. Formal counterexamples and the joint non-vacuity
  witness reside in `Papers/arxiv_2211_08845/Witnesses.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08845

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real Interval

/-- Repaired condition (ii) of Theorem 3(A):
$\sum_{k=0}^n Q_k \in L^q(\mu)$ where $Q_k(z) = |u_k(z)| / (1 - |\tau(z)|^2)^{k+\gamma}$. -/
@[expose]
def HasLqDiskUnweightedQuotientSum (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ) (n : ℕ)
    (q : ℝ) (μ : Measure ℂ) : Prop :=
  InDiskLq (fun z : ℂ ↦ ∑ k ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ k z) q μ

/-- Repaired condition (iii) of Theorem 3(A):
$Q_k \in L^q(\mu)$ for every $0 \le k \le n$. -/
@[expose]
def HasLqDiskUnweightedQuotient (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ) (n : ℕ)
    (q : ℝ) (μ : Measure ℂ) : Prop :=
  ∀ k ≤ n, InDiskLq (diskUnweightedQuotient u τ γ k) q μ

/-- Pointwise Möbius test supremum $z \mapsto \sup_{a \in \mathbb{D}} |S_{\vec{u},\tau}^n(f_a
\sigma_a^k)(z)|$ for $z \in \mathbb{D}$ (extended by `0` outside $\mathbb{D}$). -/
def diskMoebiusTestSup (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ) (n k : ℕ) (z : ℂ) : ℝ :=
  by classical exact
    if z ∈ ball (0 : ℂ) 1 then
      ⨆ a : ball (0 : ℂ) 1, ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k a.1) z‖
    else 0

/-- Condition (iv) of Theorem 3:
$\sup_{a \in \mathbb{D}} |S_{\vec{u},\tau}^n(f_a \sigma_a^k)| \in L^q(\mu)$ for $0 \le k \le n$. -/
@[expose]
def HasLqMoebiusTestSup (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ) (n : ℕ)
    (q : ℝ) (μ : Measure ℂ) : Prop :=
  ∀ k ≤ n, InDiskLq (diskMoebiusTestSup u τ γ n k) q μ

/-- Repaired pointwise monomial supremum
$z \mapsto \sup_{m \in \mathbb{N}} \max(1, m^\gamma) |S_{\vec{u},\tau}^n(p_m)(z)|$ for
$z \in \mathbb{D}$ (extended by `0` outside $\mathbb{D}$). -/
def diskMonomialWeightedSup (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  by classical exact
    if z ∈ ball (0 : ℂ) 1 then
      ⨆ m : ℕ, max 1 ((m : ℝ) ^ γ) * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖
    else 0

/-- Repaired condition (v) of Theorem 3(A):
$\sup_{m \in \mathbb{N}} \max(1, m^\gamma) |S_{\vec{u},\tau}^n(p_m)| \in L^q(\mu)$. -/
@[expose]
def HasLqMonomialWeightedSup (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ) (n : ℕ)
    (q : ℝ) (μ : Measure ℂ) : Prop :=
  InDiskLq (diskMonomialWeightedSup u τ γ n) q μ

private lemma measurable_diskSup_of_continuousOn {ι : Type*} [Nonempty ι] (g : ι → ℂ → ℝ)
    (hg_cont : ∀ i : ι, ContinuousOn (g i) (ball (0 : ℂ) 1))
    (hg_bdd : ∀ z ∈ ball (0 : ℂ) 1, BddAbove (Set.range fun i : ι ↦ g i z)) :
    Measurable
      (fun z : ℂ ↦ by classical exact if z ∈ ball (0 : ℂ) 1 then ⨆ i : ι, g i z else 0) := by
  classical
  refine measurable_of_Ioi fun y ↦ ?_
  have hopen : IsOpen {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ y < ⨆ i : ι, g i z} := by
    have heq : {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ y < ⨆ i : ι, g i z} =
        ⋃ i : ι, (ball (0 : ℂ) 1 ∩ (g i) ⁻¹' Set.Ioi y) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_Ioi]
      constructor
      · rintro ⟨hz, hy⟩
        obtain ⟨i, hi⟩ := (lt_ciSup_iff (hg_bdd z hz)).mp hy
        exact ⟨i, hz, hi⟩
      · rintro ⟨i, hz, hi⟩
        exact ⟨hz, hi.trans_le (le_ciSup (hg_bdd z hz) i)⟩
    rw [heq]
    refine isOpen_iUnion fun i ↦ ?_
    exact (hg_cont i).isOpen_inter_preimage isOpen_ball isOpen_Ioi
  by_cases hy0 : y < 0
  · have hset : ((fun z : ℂ ↦ if z ∈ ball (0 : ℂ) 1 then ⨆ i : ι, g i z else 0) ⁻¹'
          Set.Ioi y) =
        (ball (0 : ℂ) 1)ᶜ ∪ {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ y < ⨆ i : ι, g i z} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz]
      · simp [hz, hy0]
    rw [hset]
    exact isOpen_ball.isClosed_compl.measurableSet.union hopen.measurableSet
  · push Not at hy0
    have hset : ((fun z : ℂ ↦ if z ∈ ball (0 : ℂ) 1 then ⨆ i : ι, g i z else 0) ⁻¹'
          Set.Ioi y) =
        {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ y < ⨆ i : ι, g i z} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz]
      · simp only [hz, ↓reduceIte, false_and, iff_false, not_lt]
        exact hy0
    rw [hset]
    exact hopen.measurableSet

private lemma bddAbove_diskMoebiusTest_range {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    BddAbove (Set.range fun a : ball (0 : ℂ) 1 ↦
      ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k a.1) z‖) := by
  obtain ⟨C, _, hC⟩ := lemma_2_deriv_bound_growth hγ n
  refine ⟨C * ∑ j ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ j z, ?_⟩
  rintro _ ⟨a, rfl⟩
  dsimp only
  rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz]
  calc ‖∑ j ∈ Finset.range (n + 1),
          u j z * iteratedDeriv j (diskKernelMoebiusPow γ k a.1) (τ z)‖
      ≤ ∑ j ∈ Finset.range (n + 1),
          ‖u j z * iteratedDeriv j (diskKernelMoebiusPow γ k a.1) (τ z)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), C * diskUnweightedQuotient u τ γ j z := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcongr : iteratedDeriv j (diskKernelMoebiusPow γ k a.1) (τ z) =
            iteratedDeriv j (DiskGrowthSpace.kernelMoebiusPow hγ k a.2) (τ z) := by
          refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
          exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hτ.mapsTo hz)) fun w hw ↦
            (DiskGrowthSpace.kernelMoebiusPow_apply_of_mem hγ k a.2 hw).symm
        have hτz_pos : 0 < 1 - ‖τ z‖ ^ 2 := by
          have h1 : ‖τ z‖ < 1 := mem_ball_zero_iff.mp (hτ.mapsTo hz)
          nlinarith [norm_nonneg (τ z)]
        rw [norm_mul, hcongr, diskUnweightedQuotient_apply_of_mem u τ γ j hz]
        calc ‖u j z‖ * ‖iteratedDeriv j (DiskGrowthSpace.kernelMoebiusPow hγ k a.2) (τ z)‖
            ≤ ‖u j z‖ * (C * ‖DiskGrowthSpace.kernelMoebiusPow hγ k a.2‖ *
                (1 - ‖τ z‖ ^ 2) ^ (-((j : ℝ) + γ))) := by
              gcongr; exact hC _ j hj_le (τ z) (hτ.mapsTo hz)
          _ ≤ ‖u j z‖ * (C * 1 * (1 - ‖τ z‖ ^ 2) ^ (-((j : ℝ) + γ))) := by
              have hτz_nn : 0 ≤ (1 - ‖τ z‖ ^ 2) ^ (-((j : ℝ) + γ)) :=
                (Real.rpow_pos_of_pos hτz_pos _).le
              gcongr
              exact DiskGrowthSpace.norm_kernelMoebiusPow_le hγ k a.2
          _ = C * (‖u j z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((j : ℝ) + γ))) := by ring
    _ = C * ∑ j ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ j z := by
        rw [Finset.mul_sum]

private lemma measurable_diskMoebiusTestSup {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    Measurable (diskMoebiusTestSup u τ γ n k) := by
  refine measurable_diskSup_of_continuousOn
    (fun a : ball (0 : ℂ) 1 ↦ fun z : ℂ ↦
      ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k a.1) z‖)
    (fun a ↦ continuous_norm.comp_continuousOn
      (differentiableOn_sumWeightedDiffComp hu hτ
        (differentiableOn_diskKernelMoebiusPow γ k a.2)).continuousOn)
    (fun _ hz ↦ bddAbove_diskMoebiusTest_range hτ hγ k hz)

private lemma diskMoebiusTestSup_nonneg {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (_hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) (z : ℂ) :
    0 ≤ diskMoebiusTestSup u τ γ n k z := by
  classical
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · simp only [diskMoebiusTestSup, hz, ↓reduceIte]
    have a0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
    exact le_ciSup_of_le (bddAbove_diskMoebiusTest_range hτ hγ k hz) a0 (norm_nonneg _)
  · simp [diskMoebiusTestSup, hz]

private lemma norm_le_diskMoebiusTestSup {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (_hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ)
    {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k a) z‖ ≤
      diskMoebiusTestSup u τ γ n k z := by
  classical
  simp only [diskMoebiusTestSup, hz, ↓reduceIte]
  exact le_ciSup_of_le (bddAbove_diskMoebiusTest_range hτ hγ k hz) ⟨a, ha⟩ le_rfl

private lemma diskMonomialWeightedSup_bddAbove {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) {γ : ℝ} (hγ : 0 ≤ γ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    BddAbove (Set.range fun m : ℕ ↦
      max 1 ((m : ℝ) ^ γ) * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖) := by
  obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_growth hγ n
  set Cmon : ℝ := max 1 ((2 : ℝ) ^ (2 * γ) * ((Nat.ceil γ).factorial : ℝ))
  have hCmon_pos : 0 < Cmon := by positivity
  refine ⟨C * Cmon * ∑ j ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ j z, ?_⟩
  rintro _ ⟨m, rfl⟩
  dsimp only
  have hcongr : sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z =
      sumWeightedDiffComp u τ n (DiskGrowthSpace.monomial γ hγ m) z :=
    sumWeightedDiffComp_congr_ball u hτ n
      (fun w hw ↦ (DiskGrowthSpace.monomial_apply_of_mem γ hγ m hw).symm) z
  have hS_le : ‖sumWeightedDiffComp u τ n (DiskGrowthSpace.monomial γ hγ m) z‖ ≤
      C * ‖DiskGrowthSpace.monomial γ hγ m‖ *
        ∑ j ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ j z := by
    rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz]
    calc ‖∑ j ∈ Finset.range (n + 1),
            u j z * iteratedDeriv j (DiskGrowthSpace.monomial γ hγ m) (τ z)‖
        ≤ ∑ j ∈ Finset.range (n + 1),
            ‖u j z * iteratedDeriv j (DiskGrowthSpace.monomial γ hγ m) (τ z)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1),
            C * ‖DiskGrowthSpace.monomial γ hγ m‖ * diskUnweightedQuotient u τ γ j z := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, diskUnweightedQuotient_apply_of_mem u τ γ j hz]
          calc ‖u j z‖ * ‖iteratedDeriv j (DiskGrowthSpace.monomial γ hγ m) (τ z)‖
              ≤ ‖u j z‖ * (C * ‖DiskGrowthSpace.monomial γ hγ m‖ *
                  (1 - ‖τ z‖ ^ 2) ^ (-((j : ℝ) + γ))) := by
                gcongr; exact hC _ j hj_le (τ z) (hτ.mapsTo hz)
            _ = C * ‖DiskGrowthSpace.monomial γ hγ m‖ *
                  (‖u j z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((j : ℝ) + γ))) := by ring
      _ = C * ‖DiskGrowthSpace.monomial γ hγ m‖ *
            ∑ j ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ j z := by
          rw [Finset.mul_sum]
  rw [hcongr]
  have hmon_prod : max 1 ((m : ℝ) ^ γ) * ‖DiskGrowthSpace.monomial γ hγ m‖ ≤ Cmon := by
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : (0 : ℝ) ^ γ ≤ 1 := by
        rcases eq_or_lt_of_le hγ with rfl | hγ_pos
        · simp
        · simp [Real.zero_rpow hγ_pos.ne']
      rw [Nat.cast_zero, max_eq_left h0, one_mul]
      exact (DiskGrowthSpace.norm_monomial_le_one γ hγ 0).trans (le_max_left _ _)
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      rw [max_eq_right (Real.one_le_rpow hm_ge1 hγ)]
      calc (m : ℝ) ^ γ * ‖DiskGrowthSpace.monomial γ hγ m‖
          ≤ (m : ℝ) ^ γ * ((2 : ℝ) ^ (2 * γ) * ((Nat.ceil γ).factorial : ℝ) * (m : ℝ) ^ (-γ)) := by
            gcongr; exact DiskGrowthSpace.norm_monomial_le_of_pos γ hγ hm1
        _ ≤ (m : ℝ) ^ γ * (Cmon * (m : ℝ) ^ (-γ)) := by
            gcongr; exact le_max_right _ _
        _ = Cmon * ((m : ℝ) ^ γ * (m : ℝ) ^ (-γ)) := by ring
        _ = Cmon := by rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ j z :=
    Finset.sum_nonneg fun j _ ↦ diskUnweightedQuotient_nonneg u hτ γ j z
  calc max 1 ((m : ℝ) ^ γ) * ‖sumWeightedDiffComp u τ n (DiskGrowthSpace.monomial γ hγ m) z‖
      ≤ max 1 ((m : ℝ) ^ γ) * (C * ‖DiskGrowthSpace.monomial γ hγ m‖ *
          ∑ j ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ j z) := by gcongr
    _ = C * (max 1 ((m : ℝ) ^ γ) * ‖DiskGrowthSpace.monomial γ hγ m‖) *
          ∑ j ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ j z := by ring
    _ ≤ C * Cmon * ∑ j ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ j z := by gcongr

private lemma measurable_diskMonomialWeightedSup {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Measurable (diskMonomialWeightedSup u τ γ n) :=
  measurable_diskSup_of_continuousOn
    (fun m : ℕ ↦ fun z : ℂ ↦
      max 1 ((m : ℝ) ^ γ) * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖)
    (fun m ↦ continuousOn_const.mul
      (continuous_norm.comp_continuousOn
        (differentiableOn_sumWeightedDiffComp hu hτ
          (differentiableOn_id.pow m)).continuousOn))
    (fun _ hz ↦ diskMonomialWeightedSup_bddAbove hτ hγ hz)

private lemma diskMonomialWeightedSup_nonneg {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (z : ℂ) :
    0 ≤ diskMonomialWeightedSup u τ γ n z := by
  classical
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · simp only [diskMonomialWeightedSup, hz, ↓reduceIte]
    exact le_ciSup_of_le (diskMonomialWeightedSup_bddAbove hτ hγ hz) 0 (by positivity)
  · simp [diskMonomialWeightedSup, hz]

private lemma term_le_diskMonomialWeightedSup {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) {γ : ℝ} (hγ : 0 ≤ γ) (n m : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    max 1 ((m : ℝ) ^ γ) * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ ≤
      diskMonomialWeightedSup u τ γ n z := by
  classical
  simp only [diskMonomialWeightedSup, hz, ↓reduceIte]
  exact le_ciSup_of_le (diskMonomialWeightedSup_bddAbove hτ hγ hz) m le_rfl

private lemma continuous_iteratedDeriv_diskKernelMoebiusPow_fst (γ : ℝ) (k d : ℕ)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Continuous (fun b : ball (0 : ℂ) 1 ↦
      iteratedDeriv d (diskKernelMoebiusPow γ k b.1) w) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hR_pos : 0 < (1 - ‖w‖) / 2 := by linarith
  have hcb_sub : closedBall w ((1 - ‖w‖) / 2) ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ (1 - ‖w‖) / 2 + ‖w‖ := by gcongr
      _ = (1 + ‖w‖) / 2 := by ring
      _ < 1 := by linarith
  have hc_ne : (2 * ↑Real.pi * Complex.I / (d.factorial : ℂ)) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hrep : (fun b : ball (0 : ℂ) 1 ↦
      iteratedDeriv d (diskKernelMoebiusPow γ k b.1) w) =
      fun b : ball (0 : ℂ) 1 ↦
        (2 * ↑Real.pi * Complex.I / (d.factorial : ℂ))⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            deriv (circleMap w ((1 - ‖w‖) / 2)) θ *
              (1 / (circleMap w ((1 - ‖w‖) / 2) θ - w) ^ (d + 1)) *
              diskKernelMoebiusPow γ k b.1 (circleMap w ((1 - ‖w‖) / 2) θ) := by
    ext b
    have hdiff :
        DifferentiableOn ℂ (diskKernelMoebiusPow γ k b.1) (closedBall w ((1 - ‖w‖) / 2)) :=
      (differentiableOn_diskKernelMoebiusPow γ k b.2).mono hcb_sub
    have hcif := hdiff.circleIntegral_one_div_sub_center_pow_smul hR_pos d
    have hmul := congrArg
      (fun z : ℂ ↦ (2 * ↑Real.pi * Complex.I / (d.factorial : ℂ))⁻¹ * z) hcif
    rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul] at hmul
    rw [← hmul]
    simp only [circleIntegral, smul_eq_mul, mul_assoc]
  rw [hrep]
  refine continuous_const.mul ?_
  rw [continuous_iff_continuousAt]
  intro b₀
  have hb₀1 : ‖b₀.1‖ < 1 := mem_ball_zero_iff.mp b₀.2
  have hr₀_pos : 0 < (1 - ‖b₀.1‖) / 2 := by linarith
  have hK_sub : closedBall b₀.1 ((1 - ‖b₀.1‖) / 2) ⊆ ball (0 : ℂ) 1 := by
    intro a ha
    rw [mem_closedBall, dist_eq_norm] at ha
    rw [mem_ball_zero_iff]
    calc ‖a‖ = ‖(a - b₀.1) + b₀.1‖ := by ring_nf
      _ ≤ ‖a - b₀.1‖ + ‖b₀.1‖ := norm_add_le _ _
      _ ≤ (1 - ‖b₀.1‖) / 2 + ‖b₀.1‖ := by gcongr
      _ = (1 + ‖b₀.1‖) / 2 := by ring
      _ < 1 := by linarith
  have hS_compact :
      IsCompact (closedBall b₀.1 ((1 - ‖b₀.1‖) / 2) ×ˢ closedBall w ((1 - ‖w‖) / 2)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hS_sub :
      closedBall b₀.1 ((1 - ‖b₀.1‖) / 2) ×ˢ closedBall w ((1 - ‖w‖) / 2) ⊆
        ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 :=
    Set.prod_mono hK_sub hcb_sub
  have hprod_cont : ContinuousOn
      (fun p : ℂ × ℂ ↦ ‖diskKernelMoebiusPow γ k p.1 p.2‖)
      (closedBall b₀.1 ((1 - ‖b₀.1‖) / 2) ×ˢ closedBall w ((1 - ‖w‖) / 2)) :=
    continuous_norm.comp_continuousOn
      ((continuousOn_diskKernelMoebiusPow_prod γ k).mono hS_sub)
  have hS_ne :
      (closedBall b₀.1 ((1 - ‖b₀.1‖) / 2) ×ˢ closedBall w ((1 - ‖w‖) / 2)).Nonempty :=
    ⟨(b₀.1, w), mem_closedBall_self hr₀_pos.le, mem_closedBall_self hR_pos.le⟩
  obtain ⟨⟨bM, zM⟩, _, hM_max⟩ := hS_compact.exists_isMaxOn hS_ne hprod_cont
  obtain ⟨M, hM_eq⟩ : ∃ M : ℝ,
      ∀ p ∈ closedBall b₀.1 ((1 - ‖b₀.1‖) / 2) ×ˢ closedBall w ((1 - ‖w‖) / 2),
        ‖diskKernelMoebiusPow γ k p.1 p.2‖ ≤ M :=
    ⟨‖diskKernelMoebiusPow γ k bM zM‖, fun _ hp ↦ hM_max hp⟩
  have hF_cont : ∀ θ : ℝ, Continuous (fun b : ball (0 : ℂ) 1 ↦
      deriv (circleMap w ((1 - ‖w‖) / 2)) θ *
        (1 / (circleMap w ((1 - ‖w‖) / 2) θ - w) ^ (d + 1)) *
        diskKernelMoebiusPow γ k b.1 (circleMap w ((1 - ‖w‖) / 2) θ)) := by
    intro θ
    refine continuous_const.mul ?_
    have hθ_ball : circleMap w ((1 - ‖w‖) / 2) θ ∈ ball (0 : ℂ) 1 :=
      hcb_sub (sphere_subset_closedBall (circleMap_mem_sphere w hR_pos.le θ))
    exact (continuousOn_diskKernelMoebiusPow_prod γ k).comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun b ↦ ⟨b.2, hθ_ball⟩
  have hF_meas : ∀ b : ball (0 : ℂ) 1,
      AEStronglyMeasurable (fun θ : ℝ ↦
        deriv (circleMap w ((1 - ‖w‖) / 2)) θ *
          (1 / (circleMap w ((1 - ‖w‖) / 2) θ - w) ^ (d + 1)) *
          diskKernelMoebiusPow γ k b.1 (circleMap w ((1 - ‖w‖) / 2) θ))
        (volume.restrict (Ι (0 : ℝ) (2 * Real.pi))) := by
    intro b
    refine Continuous.aestronglyMeasurable ?_
    have hderiv_cont :
        Continuous (fun θ : ℝ ↦ deriv (circleMap w ((1 - ‖w‖) / 2)) θ) := by
      simp_rw [deriv_circleMap]
      exact (continuous_circleMap 0 ((1 - ‖w‖) / 2)).mul continuous_const
    have hpow_cont :
        Continuous (fun θ : ℝ ↦ (1 : ℂ) / (circleMap w ((1 - ‖w‖) / 2) θ - w) ^ (d + 1)) := by
      refine continuous_const.div
        ((continuous_circleMap w ((1 - ‖w‖) / 2)).sub continuous_const |>.pow _) ?_
      intro θ
      exact pow_ne_zero _
        (sub_ne_zero.mpr (circleMap_ne_mem_ball (mem_ball_self hR_pos) θ))
    have hk_cont : Continuous (fun θ : ℝ ↦
        diskKernelMoebiusPow γ k b.1 (circleMap w ((1 - ‖w‖) / 2) θ)) :=
      (differentiableOn_diskKernelMoebiusPow γ k b.2).continuousOn.comp_continuous
        (continuous_circleMap w ((1 - ‖w‖) / 2)) fun θ ↦
          hcb_sub (sphere_subset_closedBall (circleMap_mem_sphere w hR_pos.le θ))
    exact (hderiv_cont.mul hpow_cont).mul hk_cont
  have h_nhds : {b : ball (0 : ℂ) 1 | b.1 ∈ closedBall b₀.1 ((1 - ‖b₀.1‖) / 2)} ∈ 𝓝 b₀ :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds b₀.1 hr₀_pos)
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ : ℝ ↦ ((1 - ‖w‖) / 2) * (1 / ((1 - ‖w‖) / 2) ^ (d + 1)) * M)
    (Eventually.of_forall hF_meas) ?_ intervalIntegrable_const ?_
  · refine Filter.Eventually.mono h_nhds fun b hb ↦ Eventually.of_forall fun θ _ ↦ ?_
    have hnorm_sub : ‖circleMap w ((1 - ‖w‖) / 2) θ - w‖ = (1 - ‖w‖) / 2 := by
      simpa [dist_eq_norm] using
        mem_sphere_iff_norm.mp (circleMap_mem_sphere w hR_pos.le θ)
    rw [norm_mul, norm_mul, deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I,
      mul_one, abs_of_pos hR_pos, norm_div, norm_one, norm_pow, hnorm_sub]
    have hθ_cb : circleMap w ((1 - ‖w‖) / 2) θ ∈ closedBall w ((1 - ‖w‖) / 2) :=
      sphere_subset_closedBall (circleMap_mem_sphere w hR_pos.le θ)
    have hMb : ‖diskKernelMoebiusPow γ k b.1 (circleMap w ((1 - ‖w‖) / 2) θ)‖ ≤ M :=
      hM_eq (b.1, circleMap w ((1 - ‖w‖) / 2) θ) ⟨hb, hθ_cb⟩
    have hpre_nn : 0 ≤ ((1 - ‖w‖) / 2) * (1 / ((1 - ‖w‖) / 2) ^ (d + 1)) := by positivity
    exact mul_le_mul_of_nonneg_left hMb hpre_nn
  · exact Eventually.of_forall fun θ _ ↦ (hF_cont θ).continuousAt

/-- Implication `(iv) ⇒ (iii)` in Theorem 3 (`Sum_of_WCO.tex:517–587`), proved by downward
induction from $k = n$ to $k = 0$ using the Möbius test functions
$g_k = f_{\tau(z)} \sigma_{\tau(z)}^k$. -/
theorem orderBounded_iv_imp_iii {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {γ : ℝ} (hγ : 0 ≤ γ) {q : ℝ} (hq : 0 < q)
    {μ : Measure ℂ}
    (hderiv : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), k ≤ n →
      ∀ (a : ℂ), a ∈ ball (0 : ℂ) 1 → ∀ (i : ℕ), i ≤ n →
        ∀ w ∈ ball (0 : ℂ) 1,
          ‖iteratedDeriv i (diskKernelMoebiusPow γ k a) w‖ ≤
            C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + γ)))
    (hiv : HasLqMoebiusTestSup u τ γ n q μ) :
    HasLqDiskUnweightedQuotient u τ γ n q μ := by
  obtain ⟨C, hC0, hderiv⟩ := hderiv
  suffices hdown : ∀ d : ℕ, d ≤ n → InDiskLq (diskUnweightedQuotient u τ γ (n - d)) q μ by
    intro k hk
    have heq : n - (n - k) = k := Nat.sub_sub_self hk
    rw [← heq]
    exact hdown (n - k) (Nat.sub_le n k)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd_le
    cases d with
    | zero =>
      rw [Nat.sub_zero]
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      refine (hiv n le_rfl |>.const_mul hq (div_nonneg zero_le_one hfac_pos.le)).mono hq
        (measurable_diskUnweightedQuotient (hu n le_rfl) hτ γ)
        (diskUnweightedQuotient_nonneg u hτ γ n)
        (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · have hτz : τ z ∈ ball (0 : ℂ) 1 := hτ.mapsTo hz
        have hS_eq : sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ n (τ z)) z =
            u n z * iteratedDeriv n (diskKernelMoebiusPow γ n (τ z)) (τ z) := by
          rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz, Finset.sum_range_succ]
          have hzero : ∑ i ∈ Finset.range n,
              u i z * iteratedDeriv i (diskKernelMoebiusPow γ n (τ z)) (τ z) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [iteratedDeriv_diskKernelMoebiusPow_self_of_lt γ (Finset.mem_range.mp hi) hτz,
              mul_zero]
          rw [hzero, zero_add]
        have hnorm_eq :
            ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ n (τ z)) z‖ =
              (n.factorial : ℝ) * diskUnweightedQuotient u τ γ n z := by
          rw [hS_eq, norm_mul, norm_iteratedDeriv_diskKernelMoebiusPow_self γ n hτz,
            diskUnweightedQuotient_apply_of_mem u τ γ n hz]
          ring
        calc diskUnweightedQuotient u τ γ n z
            = (1 / (n.factorial : ℝ)) *
                ((n.factorial : ℝ) * diskUnweightedQuotient u τ γ n z) := by
              field_simp [hfac_pos.ne']
          _ = (1 / (n.factorial : ℝ)) *
                ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ n (τ z)) z‖ := by
              rw [hnorm_eq]
          _ ≤ (1 / (n.factorial : ℝ)) * diskMoebiusTestSup u τ γ n n z := by
              gcongr; exact norm_le_diskMoebiusTestSup hu hτ hγ n hτz hz
      · rw [diskUnweightedQuotient_apply_of_notMem u τ γ n hz]
        exact mul_nonneg (div_nonneg zero_le_one hfac_pos.le)
          (diskMoebiusTestSup_nonneg hu hτ hγ n z)
    | succ d =>
      set k : ℕ := n - (d + 1)
      have hk_le : k ≤ n := Nat.sub_le n (d + 1)
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have hhigher : ∀ i : ℕ, k < i → i ≤ n → InDiskLq (diskUnweightedQuotient u τ γ i) q μ := by
        intro i hki hin
        have heq : n - (n - i) = i := Nat.sub_sub_self hin
        rw [← heq]
        exact ih (n - i) (by omega) (by omega)
      have htail_lq : InDiskLq
          (fun z : ℂ ↦ ∑ i ∈ Finset.Ioc k n, C * diskUnweightedQuotient u τ γ i z) q μ := by
        have hsum : ∀ s : Finset ℕ, (∀ i ∈ s, i ∈ Finset.Ioc k n →
            InDiskLq (fun z : ℂ ↦ C * diskUnweightedQuotient u τ γ i z) q μ) →
            InDiskLq (fun z : ℂ ↦
              ∑ i ∈ s.filter (fun i ↦ i ∈ Finset.Ioc k n),
                C * diskUnweightedQuotient u τ γ i z) q μ := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty =>
            intro _
            rw [inDiskLq_def]
            exact ⟨measurable_const, fun _ ↦ le_rfl, by simp [ENNReal.zero_rpow_of_pos hq]⟩
          | insert m s hm_not_mem ihs =>
            intro hall
            have hall_s : ∀ i ∈ s, i ∈ Finset.Ioc k n →
                InDiskLq (fun z : ℂ ↦ C * diskUnweightedQuotient u τ γ i z) q μ :=
              fun i hi hmem ↦ hall i (Finset.mem_insert_of_mem hi) hmem
            by_cases hm_mem : m ∈ Finset.Ioc k n
            · have hfilter : (insert m s).filter (fun i ↦ i ∈ Finset.Ioc k n) =
                  insert m (s.filter (fun i ↦ i ∈ Finset.Ioc k n)) := by
                simp only [Finset.filter_insert, hm_mem, ↓reduceIte]
              have hnot_mem : m ∉ s.filter (fun i ↦ i ∈ Finset.Ioc k n) := by
                simp [hm_not_mem]
              have heq_fn : (fun z : ℂ ↦
                  ∑ i ∈ (insert m s).filter (fun i ↦ i ∈ Finset.Ioc k n),
                    C * diskUnweightedQuotient u τ γ i z) =
                  fun z : ℂ ↦
                    C * diskUnweightedQuotient u τ γ m z +
                    ∑ i ∈ s.filter (fun i ↦ i ∈ Finset.Ioc k n),
                      C * diskUnweightedQuotient u τ γ i z := by
                ext z
                rw [hfilter, Finset.sum_insert hnot_mem]
              rw [heq_fn]
              exact (hall m (Finset.mem_insert_self m s) hm_mem).add hq (ihs hall_s)
            · have hfilter : (insert m s).filter (fun i ↦ i ∈ Finset.Ioc k n) =
                  s.filter (fun i ↦ i ∈ Finset.Ioc k n) := by
                simp only [Finset.filter_insert, hm_mem, ↓reduceIte]
              simp only [hfilter]
              exact ihs hall_s
        have hres := hsum (Finset.Ioc k n) fun i _ hmem ↦ by
          have hi' := Finset.mem_Ioc.mp hmem
          exact (hhigher i hi'.1 hi'.2).const_mul hq hC0.le
        have hself : (Finset.Ioc k n).filter (fun i ↦ i ∈ Finset.Ioc k n) = Finset.Ioc k n :=
          Finset.filter_true_of_mem fun _ hi ↦ hi
        rwa [hself] at hres
      have hdom_lq : InDiskLq
          (fun z : ℂ ↦ (1 / (k.factorial : ℝ)) *
            (diskMoebiusTestSup u τ γ n k z +
              ∑ i ∈ Finset.Ioc k n, C * diskUnweightedQuotient u τ γ i z)) q μ :=
        ((hiv k hk_le).add hq htail_lq).const_mul hq (div_nonneg zero_le_one hfac_pos.le)
      refine hdom_lq.mono hq
        (measurable_diskUnweightedQuotient (hu k hk_le) hτ γ)
        (diskUnweightedQuotient_nonneg u hτ γ k)
        (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · have hτz : τ z ∈ ball (0 : ℂ) 1 := hτ.mapsTo hz
        have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
        have hsplit : sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z =
            u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z) +
              ∑ i ∈ (Finset.range (n + 1)).erase k,
                u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z) := by
          rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz, ← Finset.add_sum_erase _ _ hk_mem]
        have hsub_eq : (Finset.range (n + 1)).erase k = Finset.range k ∪ Finset.Ioc k n := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
          omega
        have hdisj : Disjoint (Finset.range k) (Finset.Ioc k n) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_range, Finset.mem_Ioc] at hi1 hi2
          omega
        have htail_pt :
            ‖∑ i ∈ (Finset.range (n + 1)).erase k,
                u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ ≤
              ∑ i ∈ Finset.Ioc k n, C * diskUnweightedQuotient u τ γ i z := by
          rw [hsub_eq, Finset.sum_union hdisj]
          have hlow_zero : ∑ i ∈ Finset.range k,
              u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [iteratedDeriv_diskKernelMoebiusPow_self_of_lt γ (Finset.mem_range.mp hi) hτz,
              mul_zero]
          rw [hlow_zero, zero_add]
          calc ‖∑ i ∈ Finset.Ioc k n,
                  u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖
              ≤ ∑ i ∈ Finset.Ioc k n,
                  ‖u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ i ∈ Finset.Ioc k n, C * diskUnweightedQuotient u τ γ i z := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hi' := Finset.mem_Ioc.mp hi
                have hd_i := hderiv k hk_le (τ z) hτz i hi'.2 (τ z) hτz
                rw [norm_mul, diskUnweightedQuotient_apply_of_mem u τ γ i hz]
                calc ‖u i z‖ * ‖iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖
                    ≤ ‖u i z‖ * (C * (1 - ‖τ z‖ ^ 2) ^ (-((i : ℝ) + γ))) := by gcongr
                  _ = C * (‖u i z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((i : ℝ) + γ))) := by ring
        have hnorm_lhs : (k.factorial : ℝ) * diskUnweightedQuotient u τ γ k z =
            ‖u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ := by
          rw [norm_mul, norm_iteratedDeriv_diskKernelMoebiusPow_self γ k hτz,
            diskUnweightedQuotient_apply_of_mem u τ γ k hz]
          ring
        have htri : ‖u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ ≤
            ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z‖ +
              ‖∑ i ∈ (Finset.range (n + 1)).erase k,
                u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ := by
          have heq : u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z) =
              sumWeightedDiffComp u τ n (diskKernelMoebiusPow γ k (τ z)) z -
                ∑ i ∈ (Finset.range (n + 1)).erase k,
                  u i z * iteratedDeriv i (diskKernelMoebiusPow γ k (τ z)) (τ z) := by
            rw [hsplit, add_sub_cancel_right]
          rw [heq]
          exact norm_sub_le _ _
        calc diskUnweightedQuotient u τ γ k z
            = (1 / (k.factorial : ℝ)) *
                ((k.factorial : ℝ) * diskUnweightedQuotient u τ γ k z) := by
              field_simp [hfac_pos.ne']
          _ = (1 / (k.factorial : ℝ)) *
                ‖u k z * iteratedDeriv k (diskKernelMoebiusPow γ k (τ z)) (τ z)‖ := by
              rw [hnorm_lhs]
          _ ≤ (1 / (k.factorial : ℝ)) *
                (diskMoebiusTestSup u τ γ n k z +
                  ∑ i ∈ Finset.Ioc k n, C * diskUnweightedQuotient u τ γ i z) := by
              gcongr
              exact htri.trans (add_le_add
                (norm_le_diskMoebiusTestSup hu hτ hγ k hτz hz) htail_pt)
      · have hnonneg_tail : 0 ≤ ∑ i ∈ Finset.Ioc k n, C * diskUnweightedQuotient u τ γ i z :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg hC0.le (diskUnweightedQuotient_nonneg u hτ γ i z)
        rw [diskUnweightedQuotient_apply_of_notMem u τ γ k hz]
        exact mul_nonneg (div_nonneg zero_le_one hfac_pos.le)
          (add_nonneg (diskMoebiusTestSup_nonneg hu hτ hγ k z) hnonneg_tail)

/-- Implication `(ii) ⇒ (i)` in Theorem 3 (`Sum_of_WCO.tex:589–598`): if $\sum_{k=0}^n Q_k \in
L^q(\mu)$, then $S_{\vec{u},\tau}^n : X \to L^q(\mu)$ is order bounded. -/
theorem orderBounded_ii_imp_i {X : Type*} [Norm X] [FunLike X ℂ ℂ]
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ) {q : ℝ} (hq : 0 < q)
    {μ : Measure ℂ}
    (hderiv : ∃ C : ℝ, 0 < C ∧ ∀ (f : X) (k : ℕ), k ≤ n →
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖iteratedDeriv k f z‖ ≤ C * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + γ)))
    (hii : HasLqDiskUnweightedQuotientSum u τ γ n q μ) :
    IsOrderBoundedDiskOperator (fun f : X ↦ sumWeightedDiffComp u τ n f) q μ := by
  obtain ⟨C, hC0, hderiv⟩ := hderiv
  have hdom_lq := hii.const_mul hq hC0.le
  rw [inDiskLq_def] at hdom_lq
  rw [isOrderBoundedDiskOperator_def]
  refine ⟨fun z : ℂ ↦ C * ∑ k ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ k z,
    hdom_lq.1, hdom_lq.2.1, hdom_lq.2.2, fun f hf ↦ Eventually.of_forall fun z ↦ ?_⟩
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [sumWeightedDiffComp_apply_of_mem u τ n f hz]
    calc ‖∑ k ∈ Finset.range (n + 1), u k z * iteratedDeriv k f (τ z)‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖u k z * iteratedDeriv k f (τ z)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), C * diskUnweightedQuotient u τ γ k z := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hdk := hderiv f k hk_le (τ z) (hτ.mapsTo hz)
          have hq_nn : 0 ≤ ‖u k z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ)) := by
            have := diskUnweightedQuotient_nonneg u hτ γ k z
            rwa [diskUnweightedQuotient_apply_of_mem u τ γ k hz] at this
          rw [norm_mul, diskUnweightedQuotient_apply_of_mem u τ γ k hz]
          calc ‖u k z‖ * ‖iteratedDeriv k f (τ z)‖
              ≤ ‖u k z‖ * (C * ‖f‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ))) := by gcongr
            _ = C * (‖u k z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ))) * ‖f‖ := by ring
            _ ≤ C * (‖u k z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ))) * 1 := by gcongr
            _ = C * (‖u k z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ))) := mul_one _
      _ = C * ∑ k ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ k z := by
          rw [Finset.mul_sum]
  · simp [hz]

/-- Theorem 3, Part (A) for $X = H^\infty(\mathbb{D})$ ($\gamma = 0$):
conditions `(i)`, `(ii)`, `(iii)`, `(iv)`, and `(v)` are pairwise equivalent for
$0 < q < \infty$. -/
theorem theorem_3A_hInfty {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {q : ℝ} (hq : 0 < q) (μ : Measure ℂ) :
    List.TFAE
      [ IsOrderBoundedDiskOperator (fun f : DiskHInftySpace ↦ sumWeightedDiffComp u τ n f) q μ
      , HasLqDiskUnweightedQuotientSum u τ 0 n q μ
      , HasLqDiskUnweightedQuotient u τ 0 n q μ
      , HasLqMoebiusTestSup u τ 0 n q μ
      , HasLqMonomialWeightedSup u τ 0 n q μ ] := by
  tfae_have 1 → 5 := by
    intro h1
    rw [isOrderBoundedDiskOperator_def] at h1
    obtain ⟨h, hh_meas, hh_nn, hh_lq, hh_dom⟩ := h1
    have hmon_ae : ∀ m : ℕ, ∀ᵐ z ∂μ,
        max 1 ((m : ℝ) ^ (0 : ℝ)) *
          ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ ≤ h z := by
      intro m
      filter_upwards [hh_dom (DiskHInftySpace.monomial m)
        (DiskHInftySpace.norm_monomial m).le] with z hz_dom
      have heq : sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z =
          sumWeightedDiffComp u τ n (DiskHInftySpace.monomial m) z :=
        sumWeightedDiffComp_congr_ball u hτ n
          (fun w hw ↦ (DiskHInftySpace.monomial_apply_of_mem m hw).symm) z
      rw [Real.rpow_zero, max_self, one_mul, heq]
      exact hz_dom
    have h_lq : InDiskLq h q μ := (inDiskLq_def h q μ).mpr ⟨hh_meas, hh_nn, hh_lq⟩
    refine h_lq.mono hq
      (measurable_diskMonomialWeightedSup hu hτ le_rfl)
      (diskMonomialWeightedSup_nonneg hτ le_rfl n) ?_
    filter_upwards [ae_all_iff.mpr hmon_ae] with z hz_all
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · classical
      simp only [diskMonomialWeightedSup, hz, ↓reduceIte]
      exact ciSup_le hz_all
    · simp [diskMonomialWeightedSup, hz, hh_nn z]
  tfae_have 5 → 4 := by
    intro hv k hk
    have hdom_lq := hv.const_mul hq (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ k)
    refine hdom_lq.mono hq
      (measurable_diskMoebiusTestSup hu hτ le_rfl k)
      (diskMoebiusTestSup_nonneg hu hτ le_rfl k)
      (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · classical
      simp only [diskMoebiusTestSup, hz, ↓reduceIte]
      refine ciSup_le fun a ↦ ?_
      refine norm_sumWeightedDiffComp_diskKernelMoebiusPow_le_of_zero u hτ n k a.2 hz
        (diskMonomialWeightedSup_nonneg hτ le_rfl n z) fun m ↦ ?_
      have h1 := term_le_diskMonomialWeightedSup hτ (γ := 0) le_rfl n m (u := u) hz
      rwa [Real.rpow_zero, max_self, one_mul] at h1
    · simp [diskMoebiusTestSup, diskMonomialWeightedSup, hz]
  tfae_have 4 → 3 := by
    refine orderBounded_iv_imp_iii hu hτ le_rfl hq ?_
    obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_hInfty n
    refine ⟨C, hC0, fun k _ a ha i hi w hw ↦ ?_⟩
    have hcongr : iteratedDeriv i (diskKernelMoebiusPow 0 k a) w =
        iteratedDeriv i (DiskHInftySpace.kernelMoebiusPow k ha) w := by
      refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
      exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u' hu' ↦
        (DiskHInftySpace.kernelMoebiusPow_apply_of_mem k ha hu').symm
    have hw_pos : 0 < 1 - ‖w‖ ^ 2 := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      nlinarith [norm_nonneg w]
    rw [hcongr]
    calc ‖iteratedDeriv i (DiskHInftySpace.kernelMoebiusPow k ha) w‖
        ≤ C * ‖DiskHInftySpace.kernelMoebiusPow k ha‖ *
            (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 0)) := hC _ i hi w hw
      _ ≤ C * 1 * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 0)) := by
          have hw_nn : 0 ≤ (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 0)) :=
            (Real.rpow_pos_of_pos hw_pos _).le
          gcongr
          exact DiskHInftySpace.norm_kernelMoebiusPow_le k ha
      _ = C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 0)) := by ring
  tfae_have 3 ↔ 2 :=
    (inDiskLq_sum_iff_forall hu hτ 0 hq μ).symm
  tfae_have 2 → 1 :=
    orderBounded_ii_imp_i (X := DiskHInftySpace) hτ 0 hq (lemma_2_deriv_bound_hInfty n)
  tfae_finish

/-- Theorem 3, Part (A) for $X = A^{-\alpha}(\mathbb{D})$ ($\alpha > 0$,
$\gamma = \alpha$): conditions `(i)`, `(ii)`, `(iii)`, `(iv)`, and `(v)` are pairwise equivalent
for $0 < q < \infty$. -/
theorem theorem_3A_growth {α : ℝ} (hα : 0 < α) {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {q : ℝ} (hq : 0 < q) (μ : Measure ℂ) :
    List.TFAE
      [ IsOrderBoundedDiskOperator (fun f : DiskGrowthSpace α ↦ sumWeightedDiffComp u τ n f) q μ
      , HasLqDiskUnweightedQuotientSum u τ α n q μ
      , HasLqDiskUnweightedQuotient u τ α n q μ
      , HasLqMoebiusTestSup u τ α n q μ
      , HasLqMonomialWeightedSup u τ α n q μ ] := by
  set Cmon : ℝ := max 1 ((2 : ℝ) ^ (2 * α) * ((Nat.ceil α).factorial : ℝ))
  have hCmon_pos : 0 < Cmon := by positivity
  tfae_have 1 → 5 := by
    intro h1
    rw [isOrderBoundedDiskOperator_def] at h1
    obtain ⟨h, hh_meas, hh_nn, hh_lq, hh_dom⟩ := h1
    have hmon_ae : ∀ m : ℕ, ∀ᵐ z ∂μ,
        max 1 ((m : ℝ) ^ α) *
          ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ ≤ Cmon * h z := by
      intro m
      by_cases hm0 : m = 0
      · subst hm0
        filter_upwards [hh_dom (DiskGrowthSpace.monomial α hα.le 0)
          (DiskGrowthSpace.norm_monomial_le_one α hα.le 0)] with z hz_dom
        have heq : sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ 0) z =
            sumWeightedDiffComp u τ n (DiskGrowthSpace.monomial α hα.le 0) z :=
          sumWeightedDiffComp_congr_ball u hτ n
            (fun w hw ↦ (DiskGrowthSpace.monomial_apply_of_mem α hα.le 0 hw).symm) z
        simp only [Nat.cast_zero, Real.zero_rpow hα.ne', max_eq_left zero_le_one, one_mul, heq]
        calc ‖sumWeightedDiffComp u τ n (DiskGrowthSpace.monomial α hα.le 0) z‖
            ≤ h z := hz_dom
          _ = 1 * h z := (one_mul _).symm
          _ ≤ Cmon * h z := by
              have hh_nn_z : 0 ≤ h z := hh_nn z
              gcongr
              exact le_max_left (1 : ℝ) _
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        let c : ℝ := (m : ℝ) ^ α / Cmon
        have hc_pos : 0 < c := by positivity
        let fm : DiskGrowthSpace α := (c : ℂ) • DiskGrowthSpace.monomial α hα.le m
        have hfm_norm : ‖fm‖ ≤ 1 := by
          dsimp only [fm]
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
          calc c * ‖DiskGrowthSpace.monomial α hα.le m‖
              ≤ ((m : ℝ) ^ α / Cmon) *
                  ((2 : ℝ) ^ (2 * α) * ((Nat.ceil α).factorial : ℝ) * (m : ℝ) ^ (-α)) := by
                gcongr; exact DiskGrowthSpace.norm_monomial_le_of_pos α hα.le hm1
            _ ≤ ((m : ℝ) ^ α / Cmon) * (Cmon * (m : ℝ) ^ (-α)) := by
                gcongr; exact le_max_right _ _
            _ = ((m : ℝ) ^ α * (m : ℝ) ^ (-α)) * (Cmon / Cmon) := by ring
            _ = 1 := by
                rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero,
                  div_self hCmon_pos.ne', mul_one]
        filter_upwards [hh_dom fm hfm_norm] with z hz_dom
        have heq : sumWeightedDiffComp u τ n fm z =
            (c : ℂ) * sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z := by
          by_cases hz_mem : z ∈ ball (0 : ℂ) 1
          · have hball : ∀ w ∈ ball (0 : ℂ) 1,
                (fm : ℂ → ℂ) w = ((c : ℂ) • fun w' : ℂ ↦ w' ^ m) w := by
              intro w hw
              dsimp only [fm]
              rw [DiskWeightedBanachSpace.smul_apply, Pi.smul_apply, smul_eq_mul,
                DiskGrowthSpace.monomial_apply_of_mem α hα.le m hw]
            rw [sumWeightedDiffComp_congr_ball u hτ n hball z,
              sumWeightedDiffComp_smul u τ n (c : ℂ) (fun w : ℂ ↦ w ^ m) z]
          · simp [hz_mem]
        rw [max_eq_right (Real.one_le_rpow hm_ge1 hα.le)]
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le] at hz_dom
        have hmul := mul_le_mul_of_nonneg_left hz_dom hCmon_pos.le
        have hcancel : Cmon * (c * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖) =
            (m : ℝ) ^ α * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ := by
          dsimp only [c]
          field_simp [hCmon_pos.ne']
        linarith
    have h_lq : InDiskLq h q μ := (inDiskLq_def h q μ).mpr ⟨hh_meas, hh_nn, hh_lq⟩
    have hCmon_lq : InDiskLq (fun z : ℂ ↦ Cmon * h z) q μ := h_lq.const_mul hq hCmon_pos.le
    refine hCmon_lq.mono hq
      (measurable_diskMonomialWeightedSup hu hτ hα.le)
      (diskMonomialWeightedSup_nonneg hτ hα.le n) ?_
    filter_upwards [ae_all_iff.mpr hmon_ae] with z hz_all
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · classical
      simp only [diskMonomialWeightedSup, hz, ↓reduceIte]
      exact ciSup_le hz_all
    · simp only [diskMonomialWeightedSup, hz, ↓reduceIte]
      exact mul_nonneg hCmon_pos.le (hh_nn z)
  tfae_have 5 → 4 := by
    intro hv k hk
    set Ck : ℝ := 1 + (2 : ℝ) ^ (α + 1) * Real.exp α * (3 : ℝ) ^ k
    have hdom_lq := hv.const_mul hq (by positivity : 0 ≤ Ck)
    refine hdom_lq.mono hq
      (measurable_diskMoebiusTestSup hu hτ hα.le k)
      (diskMoebiusTestSup_nonneg hu hτ hα.le k)
      (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · classical
      simp only [diskMoebiusTestSup, hz, ↓reduceIte]
      refine ciSup_le fun a ↦ ?_
      have ha1 : ‖a.1‖ < 1 := mem_ball_zero_iff.mp a.2
      have ha_pos : 0 < 1 - ‖a.1‖ ^ 2 := by nlinarith [norm_nonneg a.1]
      have ha_sq1 : 1 - ‖a.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a.1]
      have hpt := norm_sumWeightedDiffComp_diskKernelMoebiusPow_le_of_pos u hτ n hα k a.2 hz
        (B := diskMonomialWeightedSup u τ α n z)
        (diskMonomialWeightedSup_nonneg hτ hα.le n z) fun m ↦ ?_
      · have h0_le : ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖ ≤
            diskMonomialWeightedSup u τ α n z := by
          have h0 := term_le_diskMonomialWeightedSup (u := u) hτ hα.le n 0 hz
          simp only [Nat.cast_zero, Real.zero_rpow hα.ne', max_eq_left zero_le_one, one_mul,
            pow_zero] at h0
          exact h0
        calc ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow α k a.1) z‖
            ≤ ‖a.1‖ ^ k * (1 - ‖a.1‖ ^ 2) ^ α *
                ‖sumWeightedDiffComp u τ n (fun _ : ℂ ↦ (1 : ℂ)) z‖ +
                (2 : ℝ) ^ (α + 1) * Real.exp α * (3 : ℝ) ^ k *
                  diskMonomialWeightedSup u τ α n z := hpt
          _ ≤ 1 ^ k * 1 * diskMonomialWeightedSup u τ α n z +
                (2 : ℝ) ^ (α + 1) * Real.exp α * (3 : ℝ) ^ k *
                  diskMonomialWeightedSup u τ α n z := by
              have ha_le1 : ‖a.1‖ ^ k ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg a.1) ha1.le k
              have hrpow_le1 : (1 - ‖a.1‖ ^ 2) ^ α ≤ 1 :=
                Real.rpow_le_one ha_pos.le ha_sq1 hα.le
              have hsup_nn : 0 ≤ diskMonomialWeightedSup u τ α n z :=
                diskMonomialWeightedSup_nonneg hτ hα.le n z
              gcongr
          _ = Ck * diskMonomialWeightedSup u τ α n z := by
              dsimp only [Ck]; ring
      · calc (m : ℝ) ^ α * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖
            ≤ max 1 ((m : ℝ) ^ α) * ‖sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z‖ := by
              gcongr; exact le_max_right _ _
          _ ≤ diskMonomialWeightedSup u τ α n z :=
              term_le_diskMonomialWeightedSup hτ hα.le n m hz
    · simp [diskMoebiusTestSup, diskMonomialWeightedSup, hz]
  tfae_have 4 → 3 := by
    refine orderBounded_iv_imp_iii hu hτ hα.le hq ?_
    obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_growth hα.le n
    refine ⟨C, hC0, fun k _ a ha i hi w hw ↦ ?_⟩
    have hcongr : iteratedDeriv i (diskKernelMoebiusPow α k a) w =
        iteratedDeriv i (DiskGrowthSpace.kernelMoebiusPow hα.le k ha) w := by
      refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
      exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u' hu' ↦
        (DiskGrowthSpace.kernelMoebiusPow_apply_of_mem hα.le k ha hu').symm
    have hw_pos : 0 < 1 - ‖w‖ ^ 2 := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      nlinarith [norm_nonneg w]
    rw [hcongr]
    calc ‖iteratedDeriv i (DiskGrowthSpace.kernelMoebiusPow hα.le k ha) w‖
        ≤ C * ‖DiskGrowthSpace.kernelMoebiusPow hα.le k ha‖ *
            (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + α)) := hC _ i hi w hw
      _ ≤ C * 1 * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + α)) := by
          have hw_nn : 0 ≤ (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + α)) :=
            (Real.rpow_pos_of_pos hw_pos _).le
          gcongr
          exact DiskGrowthSpace.norm_kernelMoebiusPow_le hα.le k ha
      _ = C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + α)) := by ring
  tfae_have 3 ↔ 2 :=
    (inDiskLq_sum_iff_forall hu hτ α hq μ).symm
  tfae_have 2 → 1 :=
    orderBounded_ii_imp_i (X := DiskGrowthSpace α) hτ α hq (lemma_2_deriv_bound_growth hα.le n)
  tfae_finish

/-- Theorem 3, Part (B) for $X = A_\alpha^p(\mathbb{D})$ ($0 < p < \infty$,
$\alpha > -1$, $\gamma = (\alpha + 2)/p$): conditions `(i)`, `(ii)`, `(iii)`, and `(iv)` are
pairwise equivalent for $0 < q < \infty$. -/
theorem theorem_3B_bergman {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {q : ℝ} (hq : 0 < q) (μ : Measure ℂ) :
    List.TFAE
      [ IsOrderBoundedDiskOperator
          (fun f : NormalizedWeightedBergmanSpace p α ↦ sumWeightedDiffComp u τ n f) q μ
      , HasLqDiskUnweightedQuotientSum u τ ((α + 2) / p) n q μ
      , HasLqDiskUnweightedQuotient u τ ((α + 2) / p) n q μ
      , HasLqMoebiusTestSup u τ ((α + 2) / p) n q μ ] := by
  have hγ_nn : 0 ≤ (α + 2) / p := by
    have : 0 < α + 2 := by linarith
    positivity
  tfae_have 1 → 4 := by
    intro h1 k hk
    rw [isOrderBoundedDiskOperator_def] at h1
    obtain ⟨h, hh_meas, hh_nn, hh_lq, hh_dom⟩ := h1
    have h_lq : InDiskLq h q μ := (inDiskLq_def h q μ).mpr ⟨hh_meas, hh_nn, hh_lq⟩
    refine h_lq.mono hq
      (measurable_diskMoebiusTestSup hu hτ hγ_nn k)
      (diskMoebiusTestSup_nonneg hu hτ hγ_nn k) ?_
    have ha_ae : ∀ a : ball (0 : ℂ) 1, ∀ᵐ z ∂μ,
        ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow ((α + 2) / p) k a.1) z‖ ≤ h z := by
      intro a
      filter_upwards [hh_dom (NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k a.2)
        (NormalizedWeightedBergmanSpace.norm_kernelMoebiusPow_le hp hα k a.2)] with z hz_dom
      have heq : sumWeightedDiffComp u τ n (diskKernelMoebiusPow ((α + 2) / p) k a.1) z =
          sumWeightedDiffComp u τ n
            (NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k a.2) z :=
        sumWeightedDiffComp_congr_ball u hτ n
          (fun w hw ↦
            (NormalizedWeightedBergmanSpace.kernelMoebiusPow_apply_of_mem hp hα k a.2 hw).symm) z
      rw [heq]
      exact hz_dom
    obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense (ball (0 : ℂ) 1)
    have hS_ae : ∀ᵐ z ∂μ, ∀ a ∈ S,
        ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow ((α + 2) / p) k a.1) z‖ ≤ h z :=
      (ae_ball_iff hS_cnt).mpr fun a _ ↦ ha_ae a
    filter_upwards [hS_ae] with z hz_S
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · classical
      simp only [diskMoebiusTestSup, hz, ↓reduceIte]
      refine ciSup_le fun a ↦ ?_
      have hcont_a : Continuous (fun b : ball (0 : ℂ) 1 ↦
          ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow ((α + 2) / p) k b.1) z‖) := by
        simp_rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz]
        have hsum_cont : Continuous (fun b : ball (0 : ℂ) 1 ↦
            ∑ j ∈ Finset.range (n + 1),
              u j z * iteratedDeriv j (diskKernelMoebiusPow ((α + 2) / p) k b.1) (τ z)) := by
          have hcont_range : ∀ m : ℕ, Continuous (fun b : ball (0 : ℂ) 1 ↦
              ∑ j ∈ Finset.range m,
                u j z * iteratedDeriv j (diskKernelMoebiusPow ((α + 2) / p) k b.1) (τ z)) := by
            intro m
            induction m with
            | zero => simpa using continuous_const
            | succ d ih =>
              simp_rw [Finset.sum_range_succ]
              refine ih.add (continuous_const.mul ?_)
              exact continuous_iteratedDeriv_diskKernelMoebiusPow_fst ((α + 2) / p) k d
                (hτ.mapsTo hz)
          exact hcont_range (n + 1)
        exact continuous_norm.comp hsum_cont
      exact ((isClosed_le hcont_a continuous_const).closure_subset_iff.mpr
        fun b hb ↦ hz_S b hb) (hS_dense a)
    · simp [diskMoebiusTestSup, hz, hh_nn z]
  tfae_have 4 → 3 := by
    refine orderBounded_iv_imp_iii hu hτ hγ_nn hq ?_
    obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_bergman hp hα n
    refine ⟨C, hC0, fun k _ a ha i hi w hw ↦ ?_⟩
    have hcongr : iteratedDeriv i (diskKernelMoebiusPow ((α + 2) / p) k a) w =
        iteratedDeriv i (NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha) w := by
      refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
      exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u' hu' ↦
        (NormalizedWeightedBergmanSpace.kernelMoebiusPow_apply_of_mem hp hα k ha hu').symm
    have hw_pos : 0 < 1 - ‖w‖ ^ 2 := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      nlinarith [norm_nonneg w]
    rw [hcongr]
    calc ‖iteratedDeriv i (NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha) w‖
        ≤ C * ‖NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha‖ *
            (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + (α + 2) / p)) := hC _ i hi w hw
      _ ≤ C * 1 * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + (α + 2) / p)) := by
          have hw_nn : 0 ≤ (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + (α + 2) / p)) :=
            (Real.rpow_pos_of_pos hw_pos _).le
          gcongr
          exact NormalizedWeightedBergmanSpace.norm_kernelMoebiusPow_le hp hα k ha
      _ = C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + (α + 2) / p)) := by ring
  tfae_have 3 ↔ 2 :=
    (inDiskLq_sum_iff_forall hu hτ ((α + 2) / p) hq μ).symm
  tfae_have 2 → 1 :=
    orderBounded_ii_imp_i (X := NormalizedWeightedBergmanSpace p α) hτ ((α + 2) / p) hq
      (lemma_2_deriv_bound_bergman hp hα n)
  tfae_finish

/-- Theorem 3, Part (B) for $X = H^p(\mathbb{D})$ ($0 < p < \infty$,
$\gamma = 1/p$): conditions `(i)`, `(ii)`, `(iii)`, and `(iv)` are pairwise equivalent for
$0 < q < \infty$. -/
theorem theorem_3B_hardy {p : ℝ} (hp : 0 < p) [Fact (0 < p)]
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {q : ℝ} (hq : 0 < q) (μ : Measure ℂ) :
    List.TFAE
      [ IsOrderBoundedDiskOperator
          (fun f : UnitDiscHardySpace p ↦ sumWeightedDiffComp u τ n f) q μ
      , HasLqDiskUnweightedQuotientSum u τ (1 / p) n q μ
      , HasLqDiskUnweightedQuotient u τ (1 / p) n q μ
      , HasLqMoebiusTestSup u τ (1 / p) n q μ ] := by
  have hγ_nn : 0 ≤ 1 / p := by positivity
  tfae_have 1 → 4 := by
    intro h1 k hk
    rw [isOrderBoundedDiskOperator_def] at h1
    obtain ⟨h, hh_meas, hh_nn, hh_lq, hh_dom⟩ := h1
    have h_lq : InDiskLq h q μ := (inDiskLq_def h q μ).mpr ⟨hh_meas, hh_nn, hh_lq⟩
    refine h_lq.mono hq
      (measurable_diskMoebiusTestSup hu hτ hγ_nn k)
      (diskMoebiusTestSup_nonneg hu hτ hγ_nn k) ?_
    have ha_ae : ∀ a : ball (0 : ℂ) 1, ∀ᵐ z ∂μ,
        ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow (1 / p) k a.1) z‖ ≤ h z := by
      intro a
      filter_upwards [hh_dom (UnitDiscHardySpace.kernelMoebiusPow hp k a.2)
        (UnitDiscHardySpace.norm_kernelMoebiusPow_le hp k a.2)] with z hz_dom
      have heq : sumWeightedDiffComp u τ n (diskKernelMoebiusPow (1 / p) k a.1) z =
          sumWeightedDiffComp u τ n (UnitDiscHardySpace.kernelMoebiusPow hp k a.2) z :=
        sumWeightedDiffComp_congr_ball u hτ n
          (fun w hw ↦ (UnitDiscHardySpace.kernelMoebiusPow_apply hp k a.2 hw).symm) z
      rw [heq]
      exact hz_dom
    obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense (ball (0 : ℂ) 1)
    have hS_ae : ∀ᵐ z ∂μ, ∀ a ∈ S,
        ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow (1 / p) k a.1) z‖ ≤ h z :=
      (ae_ball_iff hS_cnt).mpr fun a _ ↦ ha_ae a
    filter_upwards [hS_ae] with z hz_S
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · classical
      simp only [diskMoebiusTestSup, hz, ↓reduceIte]
      refine ciSup_le fun a ↦ ?_
      have hcont_a : Continuous (fun b : ball (0 : ℂ) 1 ↦
          ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow (1 / p) k b.1) z‖) := by
        simp_rw [sumWeightedDiffComp_apply_of_mem u τ n _ hz]
        have hsum_cont : Continuous (fun b : ball (0 : ℂ) 1 ↦
            ∑ j ∈ Finset.range (n + 1),
              u j z * iteratedDeriv j (diskKernelMoebiusPow (1 / p) k b.1) (τ z)) := by
          have hcont_range : ∀ m : ℕ, Continuous (fun b : ball (0 : ℂ) 1 ↦
              ∑ j ∈ Finset.range m,
                u j z * iteratedDeriv j (diskKernelMoebiusPow (1 / p) k b.1) (τ z)) := by
            intro m
            induction m with
            | zero => simpa using continuous_const
            | succ d ih =>
              simp_rw [Finset.sum_range_succ]
              refine ih.add (continuous_const.mul ?_)
              exact continuous_iteratedDeriv_diskKernelMoebiusPow_fst (1 / p) k d (hτ.mapsTo hz)
          exact hcont_range (n + 1)
        exact continuous_norm.comp hsum_cont
      exact ((isClosed_le hcont_a continuous_const).closure_subset_iff.mpr
        fun b hb ↦ hz_S b hb) (hS_dense a)
    · simp [diskMoebiusTestSup, hz, hh_nn z]
  tfae_have 4 → 3 := by
    refine orderBounded_iv_imp_iii hu hτ hγ_nn hq ?_
    obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_hardy hp n
    refine ⟨C, hC0, fun k _ a ha i hi w hw ↦ ?_⟩
    have hcongr : iteratedDeriv i (diskKernelMoebiusPow (1 / p) k a) w =
        iteratedDeriv i (UnitDiscHardySpace.kernelMoebiusPow hp k ha) w := by
      refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
      exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u' hu' ↦
        (UnitDiscHardySpace.kernelMoebiusPow_apply hp k ha hu').symm
    have hw_pos : 0 < 1 - ‖w‖ ^ 2 := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      nlinarith [norm_nonneg w]
    rw [hcongr]
    calc ‖iteratedDeriv i (UnitDiscHardySpace.kernelMoebiusPow hp k ha) w‖
        ≤ C * ‖UnitDiscHardySpace.kernelMoebiusPow hp k ha‖ *
            (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 1 / p)) := hC _ i hi w hw
      _ ≤ C * 1 * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 1 / p)) := by
          have hw_nn : 0 ≤ (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 1 / p)) :=
            (Real.rpow_pos_of_pos hw_pos _).le
          gcongr
          exact UnitDiscHardySpace.norm_kernelMoebiusPow_le hp k ha
      _ = C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 1 / p)) := by ring
  tfae_have 3 ↔ 2 :=
    (inDiskLq_sum_iff_forall hu hτ (1 / p) hq μ).symm
  tfae_have 2 → 1 :=
    orderBounded_ii_imp_i (X := UnitDiscHardySpace p) hτ (1 / p) hq
      (lemma_2_deriv_bound_hardy hp n)
  tfae_finish

/-- Specialization of Theorem 3 to the weighted Bergman target space
$Y = A_\beta^q(\mathbb{D})$ ($\mu = dA_\beta$). -/
theorem theorem_3A_hInfty_bergmanTarget {β : ℝ}
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {q : ℝ} (hq : 0 < q) :
    IsOrderBoundedDiskOperator
        (fun f : DiskHInftySpace ↦ sumWeightedDiffComp u τ n f) q
        (normalizedWeightedDiskAreaMeasure β) ↔
      HasLqDiskUnweightedQuotient u τ 0 n q (normalizedWeightedDiskAreaMeasure β) :=
  (theorem_3A_hInfty hu hτ hq (normalizedWeightedDiskAreaMeasure β)).out 1 3

/-- Specialization of Theorem 3(B) to $X = A_\alpha^p(\mathbb{D})$ and
$Y = A_\beta^q(\mathbb{D})$ ($\mu = dA_\beta$). -/
theorem theorem_3B_bergman_bergmanTarget {p α β : ℝ} (hp : 0 < p) (hα : -1 < α)
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {q : ℝ} (hq : 0 < q) :
    IsOrderBoundedDiskOperator
        (fun f : NormalizedWeightedBergmanSpace p α ↦ sumWeightedDiffComp u τ n f) q
        (normalizedWeightedDiskAreaMeasure β) ↔
      HasLqDiskUnweightedQuotient u τ ((α + 2) / p) n q
        (normalizedWeightedDiskAreaMeasure β) :=
  (theorem_3B_bergman hp hα hu hτ hq (normalizedWeightedDiskAreaMeasure β)).out 1 3

/-- Specialization of Theorem 3(A) to $X = A^{-\alpha}(\mathbb{D})$ ($\alpha > 0$) and
$Y = A_\beta^q(\mathbb{D})$ ($\mu = dA_\beta$). -/
theorem theorem_3A_growth_bergmanTarget {α β : ℝ} (hα : 0 < α)
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {q : ℝ} (hq : 0 < q) :
    IsOrderBoundedDiskOperator
        (fun f : DiskGrowthSpace α ↦ sumWeightedDiffComp u τ n f) q
        (normalizedWeightedDiskAreaMeasure β) ↔
      HasLqDiskUnweightedQuotient u τ α n q (normalizedWeightedDiskAreaMeasure β) :=
  (theorem_3A_growth hα hu hτ hq (normalizedWeightedDiskAreaMeasure β)).out 1 3

/-- Specialization of Theorem 3(B) to $X = H^p(\mathbb{D})$ ($0 < p < \infty$) and
$Y = A_\beta^q(\mathbb{D})$ ($\mu = dA_\beta$). -/
theorem theorem_3B_hardy_bergmanTarget {p β : ℝ} (hp : 0 < p) [Fact (0 < p)]
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {q : ℝ} (hq : 0 < q) :
    IsOrderBoundedDiskOperator
        (fun f : UnitDiscHardySpace p ↦ sumWeightedDiffComp u τ n f) q
        (normalizedWeightedDiskAreaMeasure β) ↔
      HasLqDiskUnweightedQuotient u τ (1 / p) n q (normalizedWeightedDiskAreaMeasure β) :=
  (theorem_3B_hardy hp hu hτ hq (normalizedWeightedDiskAreaMeasure β)).out 1 3

end Papers.arxiv_2211_08845
