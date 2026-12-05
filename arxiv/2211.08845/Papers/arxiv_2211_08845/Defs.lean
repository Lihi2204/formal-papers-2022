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

public import PaperLib.Analysis.Complex.WeightedBanach.Basic
public import PaperLib.Analysis.Complex.WeightedBanach.Bergman
public import PaperLib.Analysis.Complex.WeightedBanach.BergmanCore
public import PaperLib.Analysis.Complex.WeightedBanach.HardyNormal
public import PaperLib.Analysis.Complex.WeightedBanach.MoebiusKernels
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Definitions, Operator Predicates, and Preliminary Lemmas for $S_{\vec{u},\tau}^n$

This module formalizes the foundational definitions and preliminary results from Sections 1 and 2
of Aakriti Sharma and Ajay K. Sharma, *"Compact and order bounded sum of weighted
differentiation composition operators"* (`arXiv:2211.08845v1`):

1. **Sum of weighted differentiation composition operators**: `sumWeightedDiffComp u τ n f`,
   representing $S_{\vec{u},\tau}^n(f)(z) = \sum_{k=0}^n u_k(z) f^{(k)}(\tau(z))$ on
   $\mathbb{D} = \mathrm{Metric.ball}\ (0 : \mathbb{C})\ 1$ (extended by `0` outside $\mathbb{D}$),
   together with linearity, holomorphicity, and lifting to `Complex.DiskWeightedBanachSpace ν`.
2. **Boundedness, compactness, and order boundedness**: `IsBoundedDiskOperator`,
   `IsCompactDiskOperator`, and `IsOrderBoundedDiskOperator`, plus norm-characterization bridges.
3. **Boundary-growth, vanishing, and $L^q(\mu)$ conditions**: `diskWeightQuotient`,
   `HasBoundedDiskWeightQuotient`, `HasBoundedDiskWeightSum`, `HasVanishingDiskWeightQuotient`,
   `HasVanishingDiskWeightSum`, `diskUnweightedQuotient`, and `InDiskLq`.
4. **Section 2 Preliminary Lemmas**: monomial norm
   asymptotics, Cauchy derivative evaluation bounds, and unit-ball bounds for Möbius test
   functions $f_a \sigma_a^k$ across $H^\infty(\mathbb{D})$, $A^{-\alpha}(\mathbb{D})$,
   $A_\alpha^p(\mathbb{D})$, and $H^p(\mathbb{D})$.

## Main declarations

* `Papers.arxiv_2211_08845.IsHolomorphicSelfMapOnDisk`
* `Papers.arxiv_2211_08845.sumWeightedDiffComp`,
  `Papers.arxiv_2211_08845.sumWeightedDiffCompWeighted`
* `Papers.arxiv_2211_08845.IsBoundedDiskOperator`,
  `Papers.arxiv_2211_08845.IsCompactDiskOperator`,
  `Papers.arxiv_2211_08845.IsOrderBoundedDiskOperator`
* `Papers.arxiv_2211_08845.diskWeightQuotient`,
  `Papers.arxiv_2211_08845.HasBoundedDiskWeightQuotient`,
  `Papers.arxiv_2211_08845.HasBoundedDiskWeightSum`,
  `Papers.arxiv_2211_08845.HasVanishingDiskWeightQuotient`,
  `Papers.arxiv_2211_08845.HasVanishingDiskWeightSum`,
  `Papers.arxiv_2211_08845.diskUnweightedQuotient`,
  `Papers.arxiv_2211_08845.InDiskLq`,
  `Papers.arxiv_2211_08845.inDiskLq_iff_memLp`

## Source correspondence

* `Sum_of_WCO.tex` (`arXiv:2211.08845v1`):
  - Section 1 (lines 88–105): `IsHolomorphicSelfMapOnDisk`, `sumWeightedDiffComp`,
    `IsBoundedDiskOperator`, `IsCompactDiskOperator`, `IsOrderBoundedDiskOperator`.
  - Section 2 (, , , , lines 106–138):
    `lemma_1_monomial_norm_growth`, `lemma_1_monomial_norm_bergman`,
    `lemma_2_deriv_bound_hInfty`, `lemma_2_deriv_bound_growth`,
    `lemma_2_deriv_bound_bergman`, `lemma_2_deriv_bound_hardy`,
    `lemma_3_test_norm_hInfty`, `lemma_3_test_norm_growth`,
    `lemma_3_test_norm_bergman`, `lemma_3_test_norm_hardy`.

## Formalization Notes

* In Lemma 1 (, `Sum_of_WCO.tex:121`), the display prints $\|p_n\|_{A^{-\alpha}} \asymp
  n^\gamma$ with a missing minus sign; the true asymptotic is $n^{-\gamma} = n^{-\alpha}$,
  recorded in `lemma_1_monomial_norm_growth` (and confirmed by Theorems 1(A)(e), 2(A)(v), 3(A)(v)).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08845

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Real

/-! ### Section 1: Holomorphic Self-Maps and $S_{\vec{u},\tau}^n$ -/

/-- A holomorphic self-map $\tau \in \mathcal{S}(\mathbb{D})$ of the open unit disc
`Metric.ball (0 : ℂ) 1`. -/
def IsHolomorphicSelfMapOnDisk (τ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ τ (ball (0 : ℂ) 1) ∧ MapsTo τ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)

/-- Definitional expansion of `IsHolomorphicSelfMapOnDisk`. -/
theorem isHolomorphicSelfMapOnDisk_def (τ : ℂ → ℂ) :
    IsHolomorphicSelfMapOnDisk τ ↔
      DifferentiableOn ℂ τ (ball (0 : ℂ) 1) ∧ MapsTo τ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  Iff.rfl

@[simp, grind =]
theorem isHolomorphicSelfMapOnDisk_iff (τ : ℂ → ℂ) :
    IsHolomorphicSelfMapOnDisk τ ↔
      DifferentiableOn ℂ τ (ball (0 : ℂ) 1) ∧ MapsTo τ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  Iff.rfl

theorem IsHolomorphicSelfMapOnDisk.differentiableOn {τ : ℂ → ℂ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) : DifferentiableOn ℂ τ (ball (0 : ℂ) 1) :=
  hτ.1

theorem IsHolomorphicSelfMapOnDisk.mapsTo {τ : ℂ → ℂ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) : MapsTo τ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  hτ.2

/-- The finite sum of weighted differentiation composition operators
$S_{\vec{u},\tau}^n(f)(z) = \sum_{k=0}^n u_k(z) f^{(k)}(\tau(z))$ on
`Metric.ball (0 : ℂ) 1`, normalized to `0` outside `Metric.ball (0 : ℂ) 1`. -/
@[expose]
def sumWeightedDiffComp (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  by classical exact
    if z ∈ ball (0 : ℂ) 1 then
      ∑ k ∈ Finset.range (n + 1), u k z * iteratedDeriv k f (τ z)
    else 0

/-- Definitional expansion of `sumWeightedDiffComp`. -/
theorem sumWeightedDiffComp_def (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    sumWeightedDiffComp u τ n f z =
      by classical exact
        if z ∈ ball (0 : ℂ) 1 then
          ∑ k ∈ Finset.range (n + 1), u k z * iteratedDeriv k f (τ z)
        else 0 :=
  rfl

@[simp, grind =]
theorem sumWeightedDiffComp_apply_of_mem (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (n : ℕ) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    sumWeightedDiffComp u τ n f z =
      ∑ k ∈ Finset.range (n + 1), u k z * iteratedDeriv k f (τ z) := by
  classical
  simp [sumWeightedDiffComp_def, hz]

@[simp, grind =]
theorem sumWeightedDiffComp_apply_of_notMem (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (n : ℕ) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    sumWeightedDiffComp u τ n f z = 0 := by
  classical
  simp [sumWeightedDiffComp_def, hz]

@[simp]
theorem sumWeightedDiffComp_zero (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (n : ℕ) :
    sumWeightedDiffComp u τ n 0 = 0 := by
  ext z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · simp [hz]
  · simp [hz]

theorem sumWeightedDiffComp_add (u : ℕ → ℂ → ℂ) {τ : ℂ → ℂ} (hτ : IsHolomorphicSelfMapOnDisk τ)
    (n : ℕ) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (z : ℂ) :
    sumWeightedDiffComp u τ n (f + g) z =
      sumWeightedDiffComp u τ n f z + sumWeightedDiffComp u τ n g z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · simp only [sumWeightedDiffComp_apply_of_mem _ _ _ _ hz]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hτz : τ z ∈ ball (0 : ℂ) 1 := hτ.mapsTo hz
    have hnf : ContDiffAt ℂ k f (τ z) :=
      (hf.analyticAt (isOpen_ball.mem_nhds hτz)).contDiffAt
    have hng : ContDiffAt ℂ k g (τ z) :=
      (hg.analyticAt (isOpen_ball.mem_nhds hτz)).contDiffAt
    have hadd : iteratedDeriv k (f + g) (τ z) =
        iteratedDeriv k f (τ z) + iteratedDeriv k g (τ z) :=
      iteratedDeriv_fun_add hnf hng
    rw [hadd, mul_add]
  · simp [hz]

theorem sumWeightedDiffComp_smul (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ)
    (n : ℕ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    sumWeightedDiffComp u τ n (c • f) z = c * sumWeightedDiffComp u τ n f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · simp only [sumWeightedDiffComp_apply_of_mem _ _ _ _ hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_const_smul_field c f, smul_eq_mul]
    ring
  · simp [hz]

theorem sumWeightedDiffComp_sub (u : ℕ → ℂ → ℂ) {τ : ℂ → ℂ} (hτ : IsHolomorphicSelfMapOnDisk τ)
    (n : ℕ) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (z : ℂ) :
    sumWeightedDiffComp u τ n (f - g) z =
      sumWeightedDiffComp u τ n f z - sumWeightedDiffComp u τ n g z := by
  have hsub : f - g = f + (-1 : ℂ) • g := by
    ext w
    simp [sub_eq_add_neg]
  rw [hsub, sumWeightedDiffComp_add u hτ n hf (hg.const_smul (-1 : ℂ)) z,
    sumWeightedDiffComp_smul u τ n (-1 : ℂ) g z]
  ring

/-- Holomorphicity of $S_{\vec{u},\tau}^n(f)$ on `Metric.ball (0 : ℂ) 1` when each weight $u_k$
and $f$ are holomorphic on `Metric.ball (0 : ℂ) 1` and $\tau$ is a holomorphic self-map. -/
theorem differentiableOn_sumWeightedDiffComp {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (sumWeightedDiffComp u τ n f) (ball (0 : ℂ) 1) := by
  have hderiv_holo : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) (ball (0 : ℂ) 1) := by
    intro m
    induction m with
    | zero => simpa [iteratedDeriv_zero] using hf
    | succ d ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv isOpen_ball
  refine DifferentiableOn.congr ?_ fun z hz ↦ sumWeightedDiffComp_apply_of_mem u τ n f hz
  refine DifferentiableOn.fun_sum fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (hu k hk_le).mul ((hderiv_holo k).comp hτ.differentiableOn hτ.mapsTo)

/-- Lift $S_{\vec{u},\tau}^n(f)$ into `Complex.DiskWeightedBanachSpace ν` given a uniform
weighted supremum bound on `Metric.ball (0 : ℂ) 1`. -/
def sumWeightedDiffCompWeighted (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (n : ℕ) (ν : ℂ → ℝ)
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {B : ℝ}
    (hB : ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖sumWeightedDiffComp u τ n f z‖ ≤ B) :
    DiskWeightedBanachSpace ν :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn ν (sumWeightedDiffComp u τ n f)
    (differentiableOn_sumWeightedDiffComp hu hτ hf) hB

@[simp, grind =]
theorem sumWeightedDiffCompWeighted_apply_of_mem (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (n : ℕ)
    (ν : ℂ → ℝ) (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {B : ℝ}
    (hB : ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖sumWeightedDiffComp u τ n f z‖ ≤ B)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    sumWeightedDiffCompWeighted u τ n ν hu hτ f hf hB z = sumWeightedDiffComp u τ n f z :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem ν _ _ hB hz

@[grind =]
theorem sumWeightedDiffCompWeighted_apply_of_notMem (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (n : ℕ)
    (ν : ℂ → ℝ) (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {B : ℝ}
    (hB : ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖sumWeightedDiffComp u τ n f z‖ ≤ B)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    sumWeightedDiffCompWeighted u τ n ν hu hτ f hf hB z = 0 :=
  DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_notMem ν _ _ hB hz

theorem norm_sumWeightedDiffCompWeighted_le (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (n : ℕ)
    (ν : ℂ → ℝ) (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {B : ℝ}
    (hB : ∀ z ∈ ball (0 : ℂ) 1, ν z * ‖sumWeightedDiffComp u τ n f z‖ ≤ B) :
    ‖sumWeightedDiffCompWeighted u τ n ν hu hτ f hf hB‖ ≤ B :=
  DiskWeightedBanachSpace.norm_le_of_forall_mem_ball _ fun z hz ↦ by
    rw [sumWeightedDiffCompWeighted_apply_of_mem u τ n ν hu hτ f hf hB hz]
    exact hB z hz

/-! ### Section 2: Bounded, Compact, and Order Bounded Operator Predicates -/

/-- An operator $T : X \to Y$ between bornological spaces is bounded if it maps every bounded
set in $X$ to a bounded set in $Y$. -/
def IsBoundedDiskOperator {X Y : Type*} [Bornology X] [Bornology Y] (T : X → Y) : Prop :=
  ∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (T '' s)

/-- Definitional expansion of `IsBoundedDiskOperator`. -/
theorem isBoundedDiskOperator_def {X Y : Type*} [Bornology X] [Bornology Y] (T : X → Y) :
    IsBoundedDiskOperator T ↔
      ∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (T '' s) :=
  Iff.rfl

/-- Characterization of `IsBoundedDiskOperator` by a homogeneous norm bound
`‖T x‖ ≤ C * ‖x‖` on quasi-normed spaces over `ℂ`. -/
theorem isBoundedDiskOperator_iff_norm_le {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [Norm X] [Bornology X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : X → Y}
    (hT_zero : T 0 = 0)
    (hT_smul : ∀ (c : ℂ) (x : X), T (c • x) = c • T x)
    (hX_bdd : ∀ s : Set X, Bornology.IsBounded s ↔ ∃ C : ℝ, ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ C)
    (hX_norm_nonneg : ∀ x : X, 0 ≤ ‖x‖)
    (hX_norm_zero : ∀ x : X, ‖x‖ = 0 → x = 0)
    (hX_norm_smul : ∀ (c : ℂ) (x : X), ‖c • x‖ = ‖c‖ * ‖x‖)
    (hX_tri : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : X, ‖x - y‖ ≤ K * (‖x‖ + ‖y‖)) :
    IsBoundedDiskOperator T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖T x‖ ≤ C * ‖x‖ := by
  constructor
  · intro hT
    obtain ⟨K, _, hK⟩ := hX_tri
    have hball_bdd : Bornology.IsBounded {x : X | ‖x‖ ≤ 1} := by
      rw [hX_bdd]
      refine ⟨K * 2, fun x hx y hy ↦ ?_⟩
      have hx1 : ‖x‖ ≤ 1 := hx
      have hy1 : ‖y‖ ≤ 1 := hy
      calc ‖x - y‖ ≤ K * (‖x‖ + ‖y‖) := hK x y
        _ ≤ K * (1 + 1) := by gcongr
        _ = K * 2 := by ring
    obtain ⟨C0, hC0⟩ := Metric.isBounded_iff.mp (hT _ hball_bdd)
    have h0_mem : (0 : X) ∈ {x : X | ‖x‖ ≤ 1} := by
      change ‖(0 : X)‖ ≤ 1
      have h0eq : (0 : X) = (0 : ℂ) • (0 : X) := (zero_smul ℂ (0 : X)).symm
      rw [h0eq, hX_norm_smul, norm_zero, zero_mul]
      exact zero_le_one
    refine ⟨max C0 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx0 : ‖x‖ = 0
    · rw [hX_norm_zero x hx0, hT_zero, norm_zero]
      exact mul_nonneg (le_max_right _ _) (hX_norm_nonneg 0)
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (hX_norm_nonneg x) (Ne.symm hx0)
      set y : X := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hy_norm : ‖y‖ = 1 := by
        rw [hX_norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx0]
      have hy_mem : y ∈ {u : X | ‖u‖ ≤ 1} := hy_norm.le
      have hTy : ‖T y‖ ≤ max C0 0 := by
        have hd := hC0 ⟨y, hy_mem, rfl⟩ ⟨0, h0_mem, rfl⟩
        rw [hT_zero, dist_zero_right] at hd
        exact hd.trans (le_max_left _ _)
      have hx_eq : x = ((‖x‖ : ℝ) : ℂ) • y := by
        simp only [y, smul_smul]
        have hmul : ((‖x‖ : ℝ) : ℂ) * ((‖x‖⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ hx0
        rw [hmul, one_smul]
      calc ‖T x‖ = ‖T (((‖x‖ : ℝ) : ℂ) • y)‖ := by rw [← hx_eq]
        _ = ‖((‖x‖ : ℝ) : ℂ) • T y‖ := by rw [hT_smul]
        _ = ‖x‖ * ‖T y‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
        _ ≤ ‖x‖ * max C0 0 := by gcongr
        _ = max C0 0 * ‖x‖ := mul_comm _ _
  · rintro ⟨C, hC0, hC⟩ s hs
    obtain ⟨K, hK0, hK⟩ := hX_tri
    rw [hX_bdd] at hs
    obtain ⟨B, hB⟩ := hs
    rw [Metric.isBounded_iff]
    by_cases hs_ne : s.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hs_ne
      set M : ℝ := K * (max B 0 + ‖x₀‖)
      have hM_nonneg : 0 ≤ M := by
        have : 0 ≤ max B 0 + ‖x₀‖ := add_nonneg (le_max_right _ _) (hX_norm_nonneg x₀)
        exact mul_nonneg hK0 this
      have hnorm_le : ∀ x ∈ s, ‖x‖ ≤ M := by
        intro x hx
        have hx_eq : x = (x - x₀) - ((-1 : ℂ) • x₀) := by
          simp [sub_neg_eq_add, sub_add_cancel]
        have hneg : ‖(-1 : ℂ) • x₀‖ = ‖x₀‖ := by
          rw [hX_norm_smul, norm_neg, norm_one, one_mul]
        calc ‖x‖ = ‖(x - x₀) - ((-1 : ℂ) • x₀)‖ := by conv_lhs => rw [hx_eq]
          _ ≤ K * (‖x - x₀‖ + ‖(-1 : ℂ) • x₀‖) := hK _ _
          _ = K * (‖x - x₀‖ + ‖x₀‖) := by rw [hneg]
          _ ≤ K * (max B 0 + ‖x₀‖) := by
              gcongr
              exact (hB x hx x₀ hx₀).trans (le_max_left _ _)
      refine ⟨2 * (C * M), ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      calc dist (T x) (T y) = ‖T x - T y‖ := dist_eq_norm _ _
        _ ≤ ‖T x‖ + ‖T y‖ := norm_sub_le _ _
        _ ≤ C * ‖x‖ + C * ‖y‖ := add_le_add (hC x) (hC y)
        _ ≤ C * M + C * M :=
            add_le_add (mul_le_mul_of_nonneg_left (hnorm_le x hx) hC0)
              (mul_le_mul_of_nonneg_left (hnorm_le y hy) hC0)
        _ = 2 * (C * M) := by ring
    · rw [Set.not_nonempty_iff_eq_empty] at hs_ne
      simp [hs_ne]

/-- An operator $T : X \to Y$ is compact if it maps every bounded set in $X$ to a relatively
compact set in $Y$ (`IsCompact (closure (T '' s))`). -/
def IsCompactDiskOperator {X Y : Type*} [Bornology X] [TopologicalSpace Y] (T : X → Y) : Prop :=
  ∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (T '' s))

/-- Definitional expansion of `IsCompactDiskOperator`. -/
theorem isCompactDiskOperator_def {X Y : Type*} [Bornology X] [TopologicalSpace Y] (T : X → Y) :
    IsCompactDiskOperator T ↔
      ∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (T '' s)) :=
  Iff.rfl

/-- Every compact operator into a metric space is bounded. -/
theorem IsCompactDiskOperator.isBoundedDiskOperator {X Y : Type*} [Bornology X]
    [PseudoMetricSpace Y] {T : X → Y} (hT : IsCompactDiskOperator T) :
    IsBoundedDiskOperator T :=
  fun s hs ↦ (hT s hs).isBounded.subset subset_closure

/-- An operator $T : X \to L^q(\mu)$ ($0 < q < \infty$) is order bounded if there exists a
nonnegative measurable function $h \in L^q(\mu)$ dominating `‖T f z‖` $\mu$-a.e. for all `f` in
the closed unit ball `‖f‖ ≤ 1`. -/
def IsOrderBoundedDiskOperator {X : Type*} [Norm X] (T : X → ℂ → ℂ) (q : ℝ)
    (μ : Measure ℂ) : Prop :=
  ∃ h : ℂ → ℝ, Measurable h ∧ (∀ z : ℂ, 0 ≤ h z) ∧
    (∫⁻ z, ENNReal.ofReal (h z) ^ q ∂μ < ⊤) ∧
    ∀ f : X, ‖f‖ ≤ 1 → ∀ᵐ z ∂μ, ‖T f z‖ ≤ h z

/-- Definitional expansion of `IsOrderBoundedDiskOperator`. -/
theorem isOrderBoundedDiskOperator_def {X : Type*} [Norm X] (T : X → ℂ → ℂ) (q : ℝ)
    (μ : Measure ℂ) :
    IsOrderBoundedDiskOperator T q μ ↔
      ∃ h : ℂ → ℝ, Measurable h ∧ (∀ z : ℂ, 0 ≤ h z) ∧
        (∫⁻ z, ENNReal.ofReal (h z) ^ q ∂μ < ⊤) ∧
        ∀ f : X, ‖f‖ ≤ 1 → ∀ᵐ z ∂μ, ‖T f z‖ ≤ h z :=
  Iff.rfl

/-! ### Section 3: Boundary Growth, Vanishing, and $L^q(\mu)$ Conditions -/

/-- The weighted boundary quotient $\nu(z) |u_k(z)| / (1 - |\tau(z)|^2)^{k + \gamma}$ for
$z \in \mathbb{D}$. -/
@[expose]
def diskWeightQuotient (ν : ℂ → ℝ) (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  ν z * ‖u k z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ))

/-- Definitional expansion of `diskWeightQuotient`. -/
theorem diskWeightQuotient_def (ν : ℂ → ℝ) (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ) (k : ℕ) (z : ℂ) :
    diskWeightQuotient ν u τ γ k z =
      ν z * ‖u k z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ)) :=
  rfl

theorem diskWeightQuotient_nonneg {ν : ℂ → ℝ} [IsDiskWeight ν] (u : ℕ → ℂ → ℂ) {τ : ℂ → ℂ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ) (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ diskWeightQuotient ν u τ γ k z := by
  have hν : 0 ≤ ν z := (IsDiskWeight.pos hz).le
  have hτ_norm : ‖τ z‖ < 1 := mem_ball_zero_iff.mp (hτ.mapsTo hz)
  have hbase : 0 < 1 - ‖τ z‖ ^ 2 := by nlinarith [norm_nonneg (τ z)]
  exact mul_nonneg (mul_nonneg hν (norm_nonneg _)) (Real.rpow_pos_of_pos hbase _).le

/-- Condition (c) in Theorem 1: $M_k = \sup_{z \in \mathbb{D}} \nu(z)|u_k(z)| /
(1 - |\tau(z)|^2)^{k+\gamma} < \infty$. -/
@[expose]
def HasBoundedDiskWeightQuotient (ν : ℂ → ℝ) (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ)
    (k : ℕ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1, diskWeightQuotient ν u τ γ k z ≤ M

/-- Condition (b) in Theorem 1: $\sup_{z \in \mathbb{D}} \sum_{k=0}^n \nu(z)|u_k(z)| /
(1 - |\tau(z)|^2)^{k+\gamma} < \infty$. -/
@[expose]
def HasBoundedDiskWeightSum (ν : ℂ → ℝ) (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ)
    (n : ℕ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1,
    ∑ k ∈ Finset.range (n + 1), diskWeightQuotient ν u τ γ k z ≤ M

/-- Equivalence between conditions (b) and (c) in Theorem 1. -/
theorem hasBoundedDiskWeightSum_iff_forall {ν : ℂ → ℝ} [IsDiskWeight ν] (u : ℕ → ℂ → ℂ)
    {τ : ℂ → ℂ} (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ) (n : ℕ) :
    HasBoundedDiskWeightSum ν u τ γ n ↔
      ∀ k ≤ n, HasBoundedDiskWeightQuotient ν u τ γ k := by
  constructor
  · rintro ⟨M, hM0, hM⟩ k hk
    refine ⟨M, hM0, fun z hz ↦ ?_⟩
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    calc diskWeightQuotient ν u τ γ k z
        ≤ ∑ j ∈ Finset.range (n + 1), diskWeightQuotient ν u τ γ j z :=
          Finset.single_le_sum (fun j _ ↦ diskWeightQuotient_nonneg u hτ γ j hz) hk_mem
      _ ≤ M := hM z hz
  · intro hall
    choose M hM0 hM using fun k (hk : k ≤ n) ↦ hall k hk
    refine ⟨∑ k ∈ Finset.range (n + 1),
        if hk : k ≤ n then M k hk else 0, ?_, fun z hz ↦ ?_⟩
    · refine Finset.sum_nonneg fun k _ ↦ ?_
      split_ifs with hk
      · exact hM0 k hk
      · exact le_rfl
    · refine Finset.sum_le_sum fun k hk_mem ↦ ?_
      have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      rw [dite_eq_left_of_eq_true (eq_true hk)]
      exact hM k hk z hz

/-- Condition (iii) in Theorem 2: $\lim_{|\tau(z)| \to 1} \nu(z)|u_k(z)| /
(1 - |\tau(z)|^2)^{k+\gamma} = 0$. -/
@[expose]
def HasVanishingDiskWeightQuotient (ν : ℂ → ℝ) (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ)
    (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ ball (0 : ℂ) 1,
    r < ‖τ z‖ → diskWeightQuotient ν u τ γ k z < ε

/-- Condition (ii) in Theorem 2: $\lim_{|\tau(z)| \to 1} \sum_{k=0}^n \nu(z)|u_k(z)| /
(1 - |\tau(z)|^2)^{k+\gamma} = 0$. -/
@[expose]
def HasVanishingDiskWeightSum (ν : ℂ → ℝ) (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ)
    (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ ball (0 : ℂ) 1,
    r < ‖τ z‖ → ∑ k ∈ Finset.range (n + 1), diskWeightQuotient ν u τ γ k z < ε

/-- Equivalence between conditions (ii) and (iii) in Theorem 2. -/
theorem hasVanishingDiskWeightSum_iff_forall {ν : ℂ → ℝ} [IsDiskWeight ν] (u : ℕ → ℂ → ℂ)
    {τ : ℂ → ℂ} (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ) (n : ℕ) :
    HasVanishingDiskWeightSum ν u τ γ n ↔
      ∀ k ≤ n, HasVanishingDiskWeightQuotient ν u τ γ k := by
  constructor
  · intro hsum k hk ε hε
    obtain ⟨r, hr0, hr1, hr⟩ := hsum ε hε
    refine ⟨r, hr0, hr1, fun z hz hτz ↦ ?_⟩
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    calc diskWeightQuotient ν u τ γ k z
        ≤ ∑ j ∈ Finset.range (n + 1), diskWeightQuotient ν u τ γ j z :=
          Finset.single_le_sum (fun j _ ↦ diskWeightQuotient_nonneg u hτ γ j hz) hk_mem
      _ < ε := hr z hz hτz
  · intro hall ε hε
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hε' : 0 < ε / (n + 1 : ℝ) := div_pos hε hn1
    choose r hr0 hr1 hr using fun k (hk : k ≤ n) ↦ hall k hk (ε / (n + 1 : ℝ)) hε'
    let rf : ℕ → ℝ := fun k ↦ if hk : k ≤ n then r k hk else 1 / 2
    set R : ℝ := Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one rf
    refine ⟨R, ?_, ?_, fun z hz hτz ↦ ?_⟩
    · have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
      calc (0 : ℝ) < r 0 (Nat.zero_le n) := hr0 0 (Nat.zero_le n)
        _ = rf 0 := (dite_eq_left_of_eq_true (eq_true (Nat.zero_le n))).symm
        _ ≤ R := Finset.le_sup' rf h0_mem
    · rw [Finset.sup'_lt_iff]
      intro k hk_mem
      have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      dsimp only [rf]
      rw [dite_eq_left_of_eq_true (eq_true hk)]
      exact hr1 k hk
    · have hterm : ∀ k ∈ Finset.range (n + 1),
          diskWeightQuotient ν u τ γ k z < ε / (n + 1 : ℝ) := by
        intro k hk_mem
        have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
        have hRk : r k hk ≤ R := by
          calc r k hk = rf k := (dite_eq_left_of_eq_true (eq_true hk)).symm
            _ ≤ R := Finset.le_sup' rf hk_mem
        exact hr k hk z hz (lt_of_le_of_lt hRk hτz)
      calc ∑ k ∈ Finset.range (n + 1), diskWeightQuotient ν u τ γ k z
          < ∑ _k ∈ Finset.range (n + 1), (ε / (n + 1 : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one hterm
        _ = ε := by
            simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn1.ne']

/-- The unweighted boundary quotient $Q_k(z) = |u_k(z)| / (1 - |\tau(z)|^2)^{k+\gamma}$ for
$z \in \mathbb{D}$, extended by `0` outside $\mathbb{D}$. -/
@[expose]
def diskUnweightedQuotient (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  by classical exact
    if z ∈ ball (0 : ℂ) 1 then ‖u k z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ)) else 0

/-- Definitional expansion of `diskUnweightedQuotient`. -/
theorem diskUnweightedQuotient_def (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ) (k : ℕ) (z : ℂ) :
    diskUnweightedQuotient u τ γ k z =
      by classical exact
        if z ∈ ball (0 : ℂ) 1 then ‖u k z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ)) else 0 :=
  rfl

@[simp, grind =]
theorem diskUnweightedQuotient_apply_of_mem (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ) (k : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskUnweightedQuotient u τ γ k z = ‖u k z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ)) := by
  classical
  simp [diskUnweightedQuotient_def, hz]

@[simp, grind =]
theorem diskUnweightedQuotient_apply_of_notMem (u : ℕ → ℂ → ℂ) (τ : ℂ → ℂ) (γ : ℝ) (k : ℕ)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    diskUnweightedQuotient u τ γ k z = 0 := by
  classical
  simp [diskUnweightedQuotient_def, hz]

theorem diskUnweightedQuotient_nonneg (u : ℕ → ℂ → ℂ) {τ : ℂ → ℂ}
    (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ) (k : ℕ) (z : ℂ) :
    0 ≤ diskUnweightedQuotient u τ γ k z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [diskUnweightedQuotient_apply_of_mem u τ γ k hz]
    have hτ_norm : ‖τ z‖ < 1 := mem_ball_zero_iff.mp (hτ.mapsTo hz)
    have hbase : 0 < 1 - ‖τ z‖ ^ 2 := by nlinarith [norm_nonneg (τ z)]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos hbase _).le
  · simp [hz]

theorem measurable_diskUnweightedQuotient {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {k : ℕ}
    (hu : DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ) :
    Measurable (diskUnweightedQuotient u τ γ k) := by
  classical
  have heq : diskUnweightedQuotient u τ γ k = (ball (0 : ℂ) 1).piecewise
      (fun z ↦ ‖u k z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ))) 0 := by
    ext z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [hz]
    · simp [hz]
  rw [heq]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const isOpen_ball.measurableSet
  refine (continuous_norm.comp_continuousOn hu.continuousOn).mul ?_
  have hnorm_sq : ContinuousOn (fun z : ℂ ↦ 1 - ‖τ z‖ ^ 2) (ball (0 : ℂ) 1) :=
    continuousOn_const.sub
      ((continuous_norm.comp_continuousOn hτ.differentiableOn.continuousOn).pow 2)
  refine hnorm_sq.rpow_const fun z hz ↦ Or.inl ?_
  have hτ_norm : ‖τ z‖ < 1 := mem_ball_zero_iff.mp (hτ.mapsTo hz)
  nlinarith [norm_nonneg (τ z)]

/-- Membership of a nonnegative measurable function `g : ℂ → ℝ` in $L^q(\mu)$ ($0 < q < \infty$). -/
def InDiskLq (g : ℂ → ℝ) (q : ℝ) (μ : Measure ℂ) : Prop :=
  Measurable g ∧ (∀ z : ℂ, 0 ≤ g z) ∧ ∫⁻ z, ENNReal.ofReal (g z) ^ q ∂μ < ⊤

/-- Definitional expansion of `InDiskLq`. -/
theorem inDiskLq_def (g : ℂ → ℝ) (q : ℝ) (μ : Measure ℂ) :
    InDiskLq g q μ ↔
      Measurable g ∧ (∀ z : ℂ, 0 ≤ g z) ∧ ∫⁻ z, ENNReal.ofReal (g z) ^ q ∂μ < ⊤ :=
  Iff.rfl

/-- Equivalence between `InDiskLq g q μ` and Mathlib's `MeasureTheory.MemLp` for a
nonnegative measurable function `g : ℂ → ℝ` and `0 < q < ∞`. -/
theorem inDiskLq_iff_memLp {g : ℂ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ z : ℂ, 0 ≤ g z)
    {q : ℝ} (hq : 0 < q) (μ : Measure ℂ) :
    InDiskLq g q μ ↔ MemLp g (ENNReal.ofReal q) μ := by
  rw [inDiskLq_def, memLp_iff,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]
  have heq : (∫⁻ z, ‖g z‖ₑ ^ q ∂μ) = ∫⁻ z, ENNReal.ofReal (g z) ^ q ∂μ := by
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal (hg_nn z)]
  rw [heq, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq)]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hg_meas, hg_nn, h⟩⟩

theorem InDiskLq.mono {f g : ℂ → ℝ} {q : ℝ} (hq : 0 < q) {μ : Measure ℂ}
    (hf_meas : Measurable f) (hf_nn : ∀ z : ℂ, 0 ≤ f z) (hg : InDiskLq g q μ)
    (hfg : ∀ᵐ z ∂μ, f z ≤ g z) :
    InDiskLq f q μ := by
  refine ⟨hf_meas, hf_nn, lt_of_le_of_lt ?_ hg.2.2⟩
  refine lintegral_mono_ae ?_
  filter_upwards [hfg] with z hz
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hz) hq.le

theorem InDiskLq.const_mul {g : ℂ → ℝ} {q : ℝ} (hq : 0 < q) {μ : Measure ℂ}
    (hg : InDiskLq g q μ) {c : ℝ} (hc : 0 ≤ c) :
    InDiskLq (fun z ↦ c * g z) q μ := by
  refine ⟨measurable_const.mul hg.1, fun z ↦ mul_nonneg hc (hg.2.1 z), ?_⟩
  have heq : (fun z ↦ ENNReal.ofReal (c * g z) ^ q) =
      fun z ↦ ENNReal.ofReal c ^ q * ENNReal.ofReal (g z) ^ q := by
    ext z
    rw [ENNReal.ofReal_mul hc, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [heq, lintegral_const_mul _ (hg.1.ennreal_ofReal.pow_const q)]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top) hg.2.2

theorem InDiskLq.add {f g : ℂ → ℝ} {q : ℝ} (hq : 0 < q) {μ : Measure ℂ}
    (hf : InDiskLq f q μ) (hg : InDiskLq g q μ) :
    InDiskLq (fun z ↦ f z + g z) q μ := by
  refine ⟨hf.1.add hg.1, fun z ↦ add_nonneg (hf.2.1 z) (hg.2.1 z), ?_⟩
  have hdom : ∀ z : ℂ, ENNReal.ofReal (f z + g z) ^ q ≤
      (2 : ℝ≥0∞) ^ q * (ENNReal.ofReal (f z) ^ q + ENNReal.ofReal (g z) ^ q) := by
    intro z
    have hsum_le : f z + g z ≤ 2 * max (f z) (g z) := by
      have := le_max_left (f z) (g z)
      have := le_max_right (f z) (g z)
      linarith
    have h1 : ENNReal.ofReal (f z + g z) ^ q ≤
        ENNReal.ofReal (2 * max (f z) (g z)) ^ q :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hsum_le) hq.le
    have h2 : ENNReal.ofReal (2 * max (f z) (g z)) =
        2 * max (ENNReal.ofReal (f z)) (ENNReal.ofReal (g z)) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_max]
    rw [h2, ENNReal.mul_rpow_of_nonneg _ _ hq.le] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    rcases le_total (ENNReal.ofReal (f z)) (ENNReal.ofReal (g z)) with hfg | hgf
    · rw [max_eq_right hfg]
      exact le_add_of_nonneg_left zero_le
    · rw [max_eq_left hgf]
      exact le_add_of_nonneg_right zero_le
  have hmeas_sum : Measurable (fun z : ℂ ↦ ENNReal.ofReal (f z) ^ q + ENNReal.ofReal (g z) ^ q) :=
    (hf.1.ennreal_ofReal.pow_const q).add (hg.1.ennreal_ofReal.pow_const q)
  calc ∫⁻ z, ENNReal.ofReal (f z + g z) ^ q ∂μ
      ≤ ∫⁻ z, (2 : ℝ≥0∞) ^ q * (ENNReal.ofReal (f z) ^ q + ENNReal.ofReal (g z) ^ q) ∂μ :=
        lintegral_mono hdom
    _ = (2 : ℝ≥0∞) ^ q *
          ((∫⁻ z, ENNReal.ofReal (f z) ^ q ∂μ) + (∫⁻ z, ENNReal.ofReal (g z) ^ q ∂μ)) := by
        rw [lintegral_const_mul _ hmeas_sum,
          lintegral_add_left (hf.1.ennreal_ofReal.pow_const q) (fun z ↦ ENNReal.ofReal (g z) ^ q)]
    _ < ⊤ :=
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofNat_ne_top)
          (ENNReal.add_lt_top.mpr ⟨hf.2.2, hg.2.2⟩)

/-- Equivalence between conditions (ii) and (iii) in Theorem 3 (with pointwise $Q_k$). -/
theorem inDiskLq_sum_iff_forall {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ) {q : ℝ} (hq : 0 < q) (μ : Measure ℂ) :
    InDiskLq (fun z ↦ ∑ k ∈ Finset.range (n + 1), diskUnweightedQuotient u τ γ k z) q μ ↔
      ∀ k ≤ n, InDiskLq (diskUnweightedQuotient u τ γ k) q μ := by
  constructor
  · intro hsum k hk
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    refine hsum.mono hq (measurable_diskUnweightedQuotient (hu k hk) hτ γ)
      (diskUnweightedQuotient_nonneg u hτ γ k) (Eventually.of_forall fun z ↦ ?_)
    exact Finset.single_le_sum (fun j _ ↦ diskUnweightedQuotient_nonneg u hτ γ j z) hk_mem
  · intro hall
    induction n with
    | zero =>
      simpa using hall 0 le_rfl
    | succ m ih =>
      have heq : (fun z ↦ ∑ k ∈ Finset.range (m + 2), diskUnweightedQuotient u τ γ k z) =
          fun z ↦ (∑ k ∈ Finset.range (m + 1), diskUnweightedQuotient u τ γ k z) +
            diskUnweightedQuotient u τ γ (m + 1) z := by
        ext z
        rw [Finset.sum_range_succ]
      rw [heq]
      exact (ih (fun k hk ↦ hu k (Nat.le_succ_of_le hk))
        (fun k hk ↦ hall k (Nat.le_succ_of_le hk))).add hq (hall (m + 1) le_rfl)

/-! ### Section 4: Section 2 Preliminary Lemmas -/

/-- Lemma 1 for $H^\infty(\mathbb{D})$ ($\gamma = 0$): $\|z^m\|_{H^\infty} = 1$. -/
theorem lemma_1_monomial_norm_hInfty (m : ℕ) :
    ‖DiskHInftySpace.monomial m‖ = 1 :=
  DiskHInftySpace.norm_monomial m

/-- Lemma 1 for $A^{-\alpha}(\mathbb{D})$ ($\alpha \ge 0$, $\gamma = \alpha$):
two-sided asymptotics $\|z^m\|_{A^{-\alpha}} \asymp m^{-\alpha}$ for $m \ge 1$. -/
theorem lemma_1_monomial_norm_growth {α : ℝ} (hα : 0 ≤ α) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-1) * (2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) ≤ ‖DiskGrowthSpace.monomial α hα m‖ ∧
      ‖DiskGrowthSpace.monomial α hα m‖ ≤
        (2 : ℝ) ^ (2 * α) * ((Nat.ceil α).factorial : ℝ) * (m : ℝ) ^ (-α) :=
  ⟨DiskGrowthSpace.le_norm_monomial_of_pos α hα hm,
   DiskGrowthSpace.norm_monomial_le_of_pos α hα hm⟩

/-- Lemma 1 for $A_\alpha^p(\mathbb{D})$ ($0 < p < \infty$, $\alpha > -1$):
two-sided asymptotics $\|z^m\|_{A_\alpha^p} \asymp (m + 1)^{-(\alpha + 1)/p}$. -/
theorem lemma_1_monomial_norm_bergman {p α : ℝ} (hp : 0 < p) (hα : -1 < α) (m : ℕ) :
    Real.exp (-((α + 1) / p)) * (p / 2 + 2) ^ (-((α + 1) / p)) *
        (m + 1 : ℝ) ^ (-((α + 1) / p)) ≤
      ‖NormalizedWeightedBergmanSpace.monomial p α hα m‖ ∧
    ‖NormalizedWeightedBergmanSpace.monomial p α hα m‖ ≤
      max ((2 / p + 1) ^ ((α + 1) / p))
        ((α + 2) ^ ((α + 1) / p) * (p / 8) ^ (-((α + 1) / p))) *
        (m + 1 : ℝ) ^ (-((α + 1) / p)) :=
  ⟨NormalizedWeightedBergmanSpace.le_norm_monomial hp hα m,
   NormalizedWeightedBergmanSpace.norm_monomial_le hp hα m⟩

/-- Lemma 1 for $H^p(\mathbb{D})$ ($0 < p < \infty$): $\|z^m\|_{H^p} = 1$. -/
theorem lemma_1_monomial_norm_hardy (p : ℝ) [Fact (0 < p)] (m : ℕ) :
    ‖UnitDiscHardySpace.monomial p m‖ = 1 :=
  UnitDiscHardySpace.norm_monomial p m

/-- Lemma 2 for $H^\infty(\mathbb{D})$ ($\gamma = 0$). -/
theorem lemma_2_deriv_bound_hInfty (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : DiskHInftySpace) (k : ℕ), k ≤ n →
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖iteratedDeriv k f z‖ ≤ C * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + 0)) := by
  refine ⟨(n.factorial : ℝ) * (4 : ℝ) ^ (n : ℝ), by positivity, fun f k hk z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 := DiskHInftySpace.norm_iteratedDeriv_le f k hz
  have hk_fac : (k.factorial : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hk
  have hk_pow : (4 : ℝ) ^ (k : ℝ) ≤ (4 : ℝ) ^ (n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.cast_le.mpr hk)
  have hC_le : (k.factorial : ℝ) * (4 : ℝ) ^ (k : ℝ) ≤
      (n.factorial : ℝ) * (4 : ℝ) ^ (n : ℝ) := by gcongr
  have hbase_nn : 0 ≤ (1 - ‖z‖ ^ 2) ^ (-((k : ℝ))) :=
    Real.rpow_nonneg (by nlinarith [norm_nonneg z]) _
  rw [add_zero]
  calc ‖iteratedDeriv k f z‖
      ≤ (k.factorial : ℝ) * (4 : ℝ) ^ (k : ℝ) * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ))) := h1
    _ ≤ (n.factorial : ℝ) * (4 : ℝ) ^ (n : ℝ) * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (norm_nonneg f)) hbase_nn

/-- Lemma 2 for $A^{-\alpha}(\mathbb{D})$ ($\alpha \ge 0$, $\gamma = \alpha$). -/
theorem lemma_2_deriv_bound_growth {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : DiskGrowthSpace α) (k : ℕ), k ≤ n →
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖iteratedDeriv k f z‖ ≤ C * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + α)) := by
  refine ⟨(n.factorial : ℝ) * (4 : ℝ) ^ ((n : ℝ) + α), by positivity, fun f k hk z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 := DiskGrowthSpace.norm_iteratedDeriv_le hα f k hz
  have hk_fac : (k.factorial : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hk
  have hk_pow : (4 : ℝ) ^ ((k : ℝ) + α) ≤ (4 : ℝ) ^ ((n : ℝ) + α) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [show (k : ℝ) ≤ n by exact_mod_cast hk])
  have hC_le : (k.factorial : ℝ) * (4 : ℝ) ^ ((k : ℝ) + α) ≤
      (n.factorial : ℝ) * (4 : ℝ) ^ ((n : ℝ) + α) := by gcongr
  have hbase_nn : 0 ≤ (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + α)) :=
    Real.rpow_nonneg (by nlinarith [norm_nonneg z]) _
  calc ‖iteratedDeriv k f z‖
      ≤ (k.factorial : ℝ) * (4 : ℝ) ^ ((k : ℝ) + α) * ‖f‖ *
          (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + α)) := h1
    _ ≤ (n.factorial : ℝ) * (4 : ℝ) ^ ((n : ℝ) + α) * ‖f‖ *
          (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + α)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (norm_nonneg f)) hbase_nn

/-- Lemma 2 for $A_\alpha^p(\mathbb{D})$ ($0 < p < \infty$, $\alpha > -1$,
$\gamma = (\alpha + 2)/p$). -/
theorem lemma_2_deriv_bound_bergman {p α : ℝ} (hp : 0 < p) (hα : -1 < α) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : NormalizedWeightedBergmanSpace p α) (k : ℕ), k ≤ n →
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖iteratedDeriv k f z‖ ≤
          C * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + (α + 2) / p)) := by
  set C0 : ℝ := (16 * (4 : ℝ) ^ |α| / (α + 1)) ^ (1 / p)
  have hC0 : 0 < C0 := by
    have : 0 < α + 1 := by linarith
    positivity
  refine ⟨(n.factorial : ℝ) * (4 : ℝ) ^ ((n : ℝ) + (α + 2) / p) * C0,
    by positivity, fun f k hk z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 := NormalizedWeightedBergmanSpace.norm_iteratedDeriv_le hp hα f k hz
  have hk_fac : (k.factorial : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hk
  have hk_pow : (4 : ℝ) ^ ((k : ℝ) + (α + 2) / p) ≤ (4 : ℝ) ^ ((n : ℝ) + (α + 2) / p) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [show (k : ℝ) ≤ n by exact_mod_cast hk])
  have hC_le : (k.factorial : ℝ) * (4 : ℝ) ^ ((k : ℝ) + (α + 2) / p) * C0 ≤
      (n.factorial : ℝ) * (4 : ℝ) ^ ((n : ℝ) + (α + 2) / p) * C0 := by gcongr
  have hbase_nn : 0 ≤ (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + (α + 2) / p)) :=
    Real.rpow_nonneg (by nlinarith [norm_nonneg z]) _
  calc ‖iteratedDeriv k f z‖
      ≤ (k.factorial : ℝ) * (4 : ℝ) ^ ((k : ℝ) + (α + 2) / p) * C0 * ‖f‖ *
          (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + (α + 2) / p)) := h1
    _ ≤ (n.factorial : ℝ) * (4 : ℝ) ^ ((n : ℝ) + (α + 2) / p) * C0 * ‖f‖ *
          (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + (α + 2) / p)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_le (NormalizedWeightedBergmanSpace.norm_nonneg f))
          hbase_nn

/-- Lemma 2 for $H^p(\mathbb{D})$ ($0 < p < \infty$, $\gamma = 1/p$). -/
theorem lemma_2_deriv_bound_hardy {p : ℝ} (hp : 0 < p) [Fact (0 < p)] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : UnitDiscHardySpace p) (k : ℕ), k ≤ n →
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖iteratedDeriv k f z‖ ≤ C * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + 1 / p)) := by
  refine ⟨(n.factorial : ℝ) * (4 : ℝ) ^ ((n : ℝ) + 1 / p) * (4 : ℝ) ^ (1 / p),
    by positivity, fun f k hk z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 := UnitDiscHardySpace.norm_iteratedDeriv_le hp f k hz
  have hk_fac : (k.factorial : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hk
  have hk_pow : (4 : ℝ) ^ ((k : ℝ) + 1 / p) ≤ (4 : ℝ) ^ ((n : ℝ) + 1 / p) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [show (k : ℝ) ≤ n by exact_mod_cast hk])
  have hC_le : (k.factorial : ℝ) * (4 : ℝ) ^ ((k : ℝ) + 1 / p) * (4 : ℝ) ^ (1 / p) ≤
      (n.factorial : ℝ) * (4 : ℝ) ^ ((n : ℝ) + 1 / p) * (4 : ℝ) ^ (1 / p) := by gcongr
  have hbase_nn : 0 ≤ (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + 1 / p)) :=
    Real.rpow_nonneg (by nlinarith [norm_nonneg z]) _
  calc ‖iteratedDeriv k f z‖
      ≤ (k.factorial : ℝ) * (4 : ℝ) ^ ((k : ℝ) + 1 / p) * (4 : ℝ) ^ (1 / p) * ‖f‖ *
          (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + 1 / p)) := h1
    _ ≤ (n.factorial : ℝ) * (4 : ℝ) ^ ((n : ℝ) + 1 / p) * (4 : ℝ) ^ (1 / p) * ‖f‖ *
          (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + 1 / p)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_le (UnitDiscHardySpace.norm_nonneg f))
          hbase_nn

/-- Lemma 3 for $H^\infty(\mathbb{D})$: `‖f_a σ_a^k‖_{H^\infty} ≤ 1`. -/
theorem lemma_3_test_norm_hInfty (k : ℕ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖DiskHInftySpace.kernelMoebiusPow k ha‖ ≤ 1 :=
  DiskHInftySpace.norm_kernelMoebiusPow_le k ha

/-- Lemma 3 for $A^{-\alpha}(\mathbb{D})$: `‖f_a σ_a^k‖_{A^{-\alpha}} ≤ 1`. -/
theorem lemma_3_test_norm_growth {α : ℝ} (hα : 0 ≤ α) (k : ℕ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    ‖DiskGrowthSpace.kernelMoebiusPow hα k ha‖ ≤ 1 :=
  DiskGrowthSpace.norm_kernelMoebiusPow_le hα k ha

/-- Lemma 3 for $A_\alpha^p(\mathbb{D})$: `‖f_a σ_a^k‖_{A_\alpha^p} ≤ 1`. -/
theorem lemma_3_test_norm_bergman {p α : ℝ} (hp : 0 < p) (hα : -1 < α) (k : ℕ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    ‖NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha‖ ≤ 1 :=
  NormalizedWeightedBergmanSpace.norm_kernelMoebiusPow_le hp hα k ha

/-- Lemma 3 for $H^p(\mathbb{D})$: `‖f_a σ_a^k‖_{H^p} ≤ 1`. -/
theorem lemma_3_test_norm_hardy {p : ℝ} (hp : 0 < p) [Fact (0 < p)] (k : ℕ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    ‖UnitDiscHardySpace.kernelMoebiusPow hp k ha‖ ≤ 1 :=
  UnitDiscHardySpace.norm_kernelMoebiusPow_le hp k ha

end Papers.arxiv_2211_08845

