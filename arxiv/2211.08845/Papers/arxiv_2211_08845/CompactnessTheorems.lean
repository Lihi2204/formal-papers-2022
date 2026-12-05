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

public import Papers.arxiv_2211_08845.CompactnessHInfty

/-!
# Sequential Compactness (Lemma 4) and Main Compactness Characterizations (Theorem 2)

This module instantiates Lemma 4 and completes Section 4 of
Aakriti Sharma and Ajay K. Sharma, *"Compact and order bounded sum of weighted differentiation
composition operators"* (`arXiv:2211.08845v1`), across all four source spaces
$H^\infty(\mathbb{D})$, $A^{-\alpha}(\mathbb{D})$, $A_\alpha^p(\mathbb{D})$, and
$H^p(\mathbb{D})$:

1. **`lemma_4_compact_iff_hInfty`, `lemma_4_compact_iff_growth`, `lemma_4_compact_iff_bergman`,
   `lemma_4_compact_iff_hardy`**: concrete sequential compactness characterizations
   specializing `isCompactDiskOperator_iff_bounded_and_tendsto_zero` to each of the four spaces.
2. **`theorem_2A_growth`**: full 5-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv) ↔ (v)` for
   $X = A^{-\alpha}(\mathbb{D})$ ($\alpha > 0$, $\gamma = \alpha$).
3. **`theorem_2A_hInfty`**: 4-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (v)` for
   $X = H^\infty(\mathbb{D})$ ($\gamma = 0$).
4. **`theorem_2B_bergman`**: 4-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv)` for
   $X = A_\alpha^p(\mathbb{D})$ ($0 < p < \infty$, $\alpha > -1$, $\gamma = (\alpha + 2)/p$).
5. **`theorem_2B_hardy`**: 4-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv)` for
   $X = H^p(\mathbb{D})$ ($0 < p < \infty$, $\gamma = 1/p$).

## Main declarations

* `Papers.arxiv_2211_08845.lemma_4_compact_iff_hInfty`
* `Papers.arxiv_2211_08845.lemma_4_compact_iff_growth`
* `Papers.arxiv_2211_08845.lemma_4_compact_iff_bergman`
* `Papers.arxiv_2211_08845.lemma_4_compact_iff_hardy`
* `Papers.arxiv_2211_08845.theorem_2A_growth`
* `Papers.arxiv_2211_08845.theorem_2A_hInfty`
* `Papers.arxiv_2211_08845.theorem_2B_bergman`
* `Papers.arxiv_2211_08845.theorem_2B_hardy`

## Source correspondence

* `Sum_of_WCO.tex` (`arXiv:2211.08845v1`):
  - Section 2, Lemma 4 (, lines 139–141):
    `lemma_4_compact_iff_hInfty`, `lemma_4_compact_iff_growth`,
    `lemma_4_compact_iff_bergman`, `lemma_4_compact_iff_hardy`.
  - Section 4, Theorem 2 (, lines 322–484):
    - Part (A) for $A^{-\alpha}$: `theorem_2A_growth`.
    - Part (A) for $H^\infty$: `theorem_2A_hInfty`.
    - Part (B) for $A_\alpha^p$ and $H^p$: `theorem_2B_bergman`, `theorem_2B_hardy`.

## Formalization notes

* In Theorem 2(A)(iv) (`Sum_of_WCO.tex:329`), condition `(iv)` holds for $0 \le k \le n$ when
  $\gamma > 0$ (`theorem_2A_growth`), whereas for $X = H^\infty$ ($\gamma = 0$) it fails for
  every $0 \le k \le n$ whenever $u_0 \not\equiv 0$ (since $f_a \equiv 1$ and $\sigma_a(z)^k \to
  a^k$ locally uniformly as $|a| \to 1$); `theorem_2A_hInfty` states the exact 4-way equivalence
  `(i) ↔ (ii) ↔ (iii) ↔ (v)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08845

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

private lemma diskWeighted_compact_eval (ν₀ : ℂ → ℝ) [IsDiskWeight ν₀] (r : ℝ) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : DiskWeightedBanachSpace ν₀) (z : ℂ), ‖z‖ ≤ r → ‖f z‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := DiskWeightedBanachSpace.exists_norm_eval_le_on_compact
    (ν := ν₀) (isCompact_closedBall (x := (0 : ℂ)) (r := r)) (closedBall_subset_ball hr1)
  exact ⟨C, hC0, fun f z hz ↦ hC f z (by simpa [mem_closedBall_zero_iff] using hz)⟩

/-- Lemma 4 for $X = H^\infty(\mathbb{D})$:
$T : H^\infty(\mathbb{D}) \to H_\nu^\infty(\mathbb{D})$ is compact iff $T$ is bounded and
`‖T (f m)‖ → 0` for every norm-bounded sequence `(f m)` in $H^\infty(\mathbb{D})$ converging
locally uniformly to `0` on `Metric.ball (0 : ℂ) 1`. -/
theorem lemma_4_compact_iff_hInfty {ν : ℂ → ℝ} [IsDiskWeight ν]
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hτ : IsHolomorphicSelfMapOnDisk τ)
    (T : DiskHInftySpace → DiskWeightedBanachSpace ν)
    (hT_apply : ∀ (f : DiskHInftySpace) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z) :
    IsCompactDiskOperator T ↔
      IsBoundedDiskOperator T ∧
        ∀ f : ℕ → DiskHInftySpace, (∃ M : ℝ, ∀ m : ℕ, ‖f m‖ ≤ M) →
          TendstoLocallyUniformlyOn (fun m ↦ (f m : ℂ → ℂ)) (fun _ ↦ 0) atTop
            (ball (0 : ℂ) 1) →
          Tendsto (fun m ↦ ‖T (f m)‖) atTop (𝓝 0) :=
  isCompactDiskOperator_iff_bounded_and_tendsto_zero hτ hT_apply
    (fun f g z ↦ DiskWeightedBanachSpace.sub_apply f g z)
    (fun f ↦ f.differentiableOn)
    (fun _ ↦ by simp only [Metric.isBounded_iff, dist_eq_norm])
    (fun c f ↦ norm_smul c f) ⟨1, zero_le_one, fun x y ↦ by simpa using norm_sub_le x y⟩
    (fun r _ hr1 ↦ diskWeighted_compact_eval (fun _ : ℂ ↦ (1 : ℝ)) r hr1)
    (fun f M hM_nn hf_bd _ hg_holo hg_loc ↦
      let ⟨g₀, hg₀_eq, hg₀_bd⟩ :=
        DiskHInftySpace.exists_of_tendstoLocallyUniformlyOn hM_nn hf_bd hg_holo hg_loc
      ⟨g₀, hg₀_bd, hg₀_eq⟩)

/-- Lemma 4 for $X = A^{-\alpha}(\mathbb{D})$ ($\alpha > 0$):
$T : A^{-\alpha}(\mathbb{D}) \to H_\nu^\infty(\mathbb{D})$ is compact iff $T$ is bounded and
`‖T (f m)‖ → 0` for every norm-bounded sequence `(f m)` in $A^{-\alpha}(\mathbb{D})$ converging
locally uniformly to `0` on `Metric.ball (0 : ℂ) 1`. -/
theorem lemma_4_compact_iff_growth {ν : ℂ → ℝ} [IsDiskWeight ν] {α : ℝ} (hα : 0 < α)
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hτ : IsHolomorphicSelfMapOnDisk τ)
    (T : DiskGrowthSpace α → DiskWeightedBanachSpace ν)
    (hT_apply : ∀ (f : DiskGrowthSpace α) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z) :
    IsCompactDiskOperator T ↔
      IsBoundedDiskOperator T ∧
        ∀ f : ℕ → DiskGrowthSpace α, (∃ M : ℝ, ∀ m : ℕ, ‖f m‖ ≤ M) →
          TendstoLocallyUniformlyOn (fun m ↦ (f m : ℂ → ℂ)) (fun _ ↦ 0) atTop
            (ball (0 : ℂ) 1) →
          Tendsto (fun m ↦ ‖T (f m)‖) atTop (𝓝 0) :=
  isCompactDiskOperator_iff_bounded_and_tendsto_zero hτ hT_apply
    (fun f g z ↦ DiskWeightedBanachSpace.sub_apply f g z)
    (fun f ↦ f.differentiableOn)
    (fun _ ↦ by simp only [Metric.isBounded_iff, dist_eq_norm])
    (fun c f ↦ norm_smul c f) ⟨1, zero_le_one, fun x y ↦ by simpa using norm_sub_le x y⟩
    (fun r _ hr1 ↦ diskWeighted_compact_eval (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α) r hr1)
    (fun f M hM_nn hf_bd _ hg_holo hg_loc ↦
      let ⟨g₀, hg₀_eq, hg₀_bd⟩ :=
        DiskGrowthSpace.exists_of_tendstoLocallyUniformlyOn hα.le hM_nn hf_bd hg_holo hg_loc
      ⟨g₀, hg₀_bd, hg₀_eq⟩)

/-- Lemma 4 for $X = A_\alpha^p(\mathbb{D})$ ($0 < p < \infty$, $\alpha > -1$):
$T : A_\alpha^p(\mathbb{D}) \to H_\nu^\infty(\mathbb{D})$ is compact iff $T$ is bounded and
`‖T (f m)‖ → 0` for every norm-bounded sequence `(f m)` in $A_\alpha^p(\mathbb{D})$ converging
locally uniformly to `0` on `Metric.ball (0 : ℂ) 1`. -/
theorem lemma_4_compact_iff_bergman {ν : ℂ → ℝ} [IsDiskWeight ν] {p α : ℝ} (hp : 0 < p)
    (hα : -1 < α) {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hτ : IsHolomorphicSelfMapOnDisk τ)
    (T : NormalizedWeightedBergmanSpace p α → DiskWeightedBanachSpace ν)
    (hT_apply : ∀ (f : NormalizedWeightedBergmanSpace p α) (z : ℂ),
      T f z = sumWeightedDiffComp u τ n f z) :
    IsCompactDiskOperator T ↔
      IsBoundedDiskOperator T ∧
        ∀ f : ℕ → NormalizedWeightedBergmanSpace p α, (∃ M : ℝ, ∀ m : ℕ, ‖f m‖ ≤ M) →
          TendstoLocallyUniformlyOn (fun m ↦ (f m : ℂ → ℂ)) (fun _ ↦ 0) atTop
            (ball (0 : ℂ) 1) →
          Tendsto (fun m ↦ ‖T (f m)‖) atTop (𝓝 0) :=
  isCompactDiskOperator_iff_bounded_and_tendsto_zero hτ hT_apply
    (fun f g z ↦ NormalizedWeightedBergmanSpace.sub_apply f g z)
    (fun f ↦ f.differentiableOn) (fun _ ↦ NormalizedWeightedBergmanSpace.isBounded_iff)
    (fun c f ↦ NormalizedWeightedBergmanSpace.norm_smul c f)
    ⟨max 2 ((2 : ℝ) ^ (1 / p - 1)), by positivity,
      fun x y ↦ NormalizedWeightedBergmanSpace.norm_sub_le_general x 0 y |>.trans (by
        rw [sub_zero, zero_sub, NormalizedWeightedBergmanSpace.norm_neg])⟩
    (fun r hr0 hr1 ↦ by
      obtain ⟨C, hC0, hC⟩ := NormalizedWeightedBergmanSpace.exists_norm_eval_le_on_compact hp hα
        (isCompact_closedBall (x := (0 : ℂ)) (r := r)) (closedBall_subset_ball hr1)
      exact ⟨C, hC0, fun f z hz ↦ hC f z (by simpa [mem_closedBall_zero_iff] using hz)⟩)
    (fun f M hM_nn hf_bd _ hg_holo hg_loc ↦
      let ⟨g₀, hg₀_eq, hg₀_bd⟩ :=
        NormalizedWeightedBergmanSpace.exists_of_tendstoLocallyUniformlyOn hp hα
          hM_nn hf_bd hg_holo hg_loc
      ⟨g₀, hg₀_bd, hg₀_eq⟩)

/-- Lemma 4 for $X = H^p(\mathbb{D})$ ($0 < p < \infty$):
$T : H^p(\mathbb{D}) \to H_\nu^\infty(\mathbb{D})$ is compact iff $T$ is bounded and
`‖T (f m)‖ → 0` for every norm-bounded sequence `(f m)` in $H^p(\mathbb{D})$ converging
locally uniformly to `0` on `Metric.ball (0 : ℂ) 1`. -/
theorem lemma_4_compact_iff_hardy {ν : ℂ → ℝ} [IsDiskWeight ν] {p : ℝ} (hp : 0 < p) [Fact (0 < p)]
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hτ : IsHolomorphicSelfMapOnDisk τ)
    (T : UnitDiscHardySpace p → DiskWeightedBanachSpace ν)
    (hT_apply : ∀ (f : UnitDiscHardySpace p) (z : ℂ),
      T f z = sumWeightedDiffComp u τ n f z) :
    IsCompactDiskOperator T ↔
      IsBoundedDiskOperator T ∧
        ∀ f : ℕ → UnitDiscHardySpace p, (∃ M : ℝ, ∀ m : ℕ, ‖f m‖ ≤ M) →
          TendstoLocallyUniformlyOn (fun m ↦ (f m : ℂ → ℂ)) (fun _ ↦ 0) atTop
            (ball (0 : ℂ) 1) →
          Tendsto (fun m ↦ ‖T (f m)‖) atTop (𝓝 0) :=
  isCompactDiskOperator_iff_bounded_and_tendsto_zero hτ hT_apply
    (fun f g z ↦ UnitDiscHardySpace.sub_apply f g z)
    (fun f ↦ f.differentiableOn) (fun _ ↦ UnitDiscHardySpace.isBounded_iff)
    (fun c f ↦ UnitDiscHardySpace.norm_smul c f)
    ⟨max 2 ((2 : ℝ) ^ (1 / p - 1)), by positivity, fun x y ↦ by
      rw [sub_eq_add_neg]
      calc ‖x + -y‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖x‖ + ‖-y‖) :=
            UnitDiscHardySpace.norm_add_le_general x (-y)
        _ = max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖x‖ + ‖y‖) := by
            rw [UnitDiscHardySpace.norm_neg]⟩
    (fun r hr0 hr1 ↦ by
      obtain ⟨C, hC0, hC⟩ := UnitDiscHardySpace.exists_norm_eval_le_on_compact hp
        (isCompact_closedBall (x := (0 : ℂ)) (r := r)) (closedBall_subset_ball hr1)
      exact ⟨C, hC0, fun f z hz ↦ hC f z (by simpa [mem_closedBall_zero_iff] using hz)⟩)
    (fun f M hM_nn hf_bd _ hg_holo hg_loc ↦
      let ⟨g₀, hg₀_eq, hg₀_bd⟩ :=
        UnitDiscHardySpace.exists_of_tendstoLocallyUniformlyOn hp hM_nn hf_bd hg_holo hg_loc
      ⟨g₀, hg₀_bd, hg₀_eq⟩)

/-- Theorem 2, Part (A) for $X = A^{-\alpha}(\mathbb{D})$ ($\alpha > 0$,
$\gamma = \alpha$): all five conditions `(i)`, `(ii)`, `(iii)`, `(iv)`, and `(v)` are
pairwise equivalent. -/
theorem theorem_2A_growth {ν : ℂ → ℝ} [IsDiskWeight ν] {α : ℝ} (hα : 0 < α)
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ)
    (T : DiskGrowthSpace α → DiskWeightedBanachSpace ν)
    (hT_apply : ∀ (f : DiskGrowthSpace α) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z) :
    List.TFAE
      [ IsCompactDiskOperator T
      , HasVanishingDiskWeightSum ν u τ α n
      , ∀ k ≤ n, HasVanishingDiskWeightQuotient ν u τ α k
      , HasVanishingMoebiusTestNorm ν u τ α n
      , HasVanishingMonomialWeightedNorm ν u τ α n ] := by
  set Cmon : ℝ := max 1 ((2 : ℝ) ^ (2 * α) * ((Nat.ceil α).factorial : ℝ))
  have hCmon_pos : 0 < Cmon := by positivity
  tfae_have 1 → 5 := by
    intro hT_comp
    rw [lemma_4_compact_iff_growth hα hτ T hT_apply] at hT_comp
    obtain ⟨_, hseq⟩ := hT_comp
    let seq : ℕ → DiskGrowthSpace α := fun m ↦
      (((if m = 0 then (1 : ℝ) else ((m : ℝ) ^ α : ℝ)) : ℝ) : ℂ) •
        DiskGrowthSpace.monomial α hα.le m
    have hseq_bd : ∃ M : ℝ, ∀ m : ℕ, ‖seq m‖ ≤ M := by
      refine ⟨Cmon, fun m ↦ ?_⟩
      dsimp only [seq]
      rw [norm_smul, Complex.norm_real]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, norm_one, one_mul]
        exact (DiskGrowthSpace.norm_monomial_le_one α hα.le 0).trans (le_max_left _ _)
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0, Real.norm_of_nonneg (by positivity)]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        calc (m : ℝ) ^ α * ‖DiskGrowthSpace.monomial α hα.le m‖
            ≤ (m : ℝ) ^ α * (Cmon * (m : ℝ) ^ (-α)) := by
              gcongr
              exact (DiskGrowthSpace.norm_monomial_le_of_pos α hα.le hm1).trans
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          _ = Cmon * ((m : ℝ) ^ α * (m : ℝ) ^ (-α)) := by ring
          _ = Cmon := by rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hseq_loc : TendstoLocallyUniformlyOn (fun m ↦ (seq m : ℂ → ℂ)) (fun _ ↦ 0) atTop
        (ball (0 : ℂ) 1) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
      intro K hKsub hKcomp
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      by_cases hKne : K.Nonempty
      · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
          hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
        have hr_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hz₀_mem)
        have hpow_tend : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ α * ‖z₀‖ ^ m) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (tendsto_pow_const_mul_const_pow_of_lt_one (Nat.ceil α) (norm_nonneg z₀) hr_lt)
            (Eventually.of_forall fun _ ↦ by positivity) ?_
          filter_upwards [eventually_ge_atTop 1] with m hm1
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          gcongr
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (Nat.le_ceil α)
        filter_upwards [(Metric.tendsto_nhds.mp hpow_tend ε hε), eventually_ge_atTop 1] with
          m hm hm1 z hz
        rw [dist_zero_left]
        have hm0 : m ≠ 0 := by omega
        have hval : (seq m : ℂ → ℂ) z = (((m : ℝ) ^ α : ℝ) : ℂ) * z ^ m := by
          dsimp only [seq]
          rw [DiskWeightedBanachSpace.smul_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm0,
            DiskGrowthSpace.monomial_apply_of_mem α hα.le m (hKsub hz)]
        rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
        have hzr : ‖z‖ ≤ ‖z₀‖ := hz₀_max hz
        have hm' : (m : ℝ) ^ α * ‖z₀‖ ^ m < ε := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
          exact hm
        calc (m : ℝ) ^ α * ‖z‖ ^ m ≤ (m : ℝ) ^ α * ‖z₀‖ ^ m := by
              gcongr
          _ < ε := hm'
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact Eventually.of_forall fun m z hz ↦ by simp [hKne] at hz
    have hTseq_tend := hseq seq hseq_bd hseq_loc
    rw [Metric.tendsto_nhds] at hTseq_tend
    intro ε hε
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hTseq_tend ε hε)
    refine ⟨max N0 1, fun m hm z hz ↦ ?_⟩
    have hm_geN0 : N0 ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hm0 : m ≠ 0 := by omega
    have h1 := hN0 m hm_geN0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    have heq : sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z =
        sumWeightedDiffComp u τ n (DiskGrowthSpace.monomial α hα.le m) z :=
      sumWeightedDiffComp_congr_ball u hτ n
        (fun w hw ↦ (DiskGrowthSpace.monomial_apply_of_mem α hα.le m hw).symm) z
    rw [heq, ← hT_apply]
    have hsmul_T : T (seq m) z =
        (((m : ℝ) ^ α : ℝ) : ℂ) * T (DiskGrowthSpace.monomial α hα.le m) z := by
      dsimp only [seq]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0, hT_apply, hT_apply]
      have hcf :
          (((((m : ℝ) ^ α : ℝ) : ℂ) • DiskGrowthSpace.monomial α hα.le m :
            DiskGrowthSpace α) : ℂ → ℂ) =
          (((m : ℝ) ^ α : ℝ) : ℂ) • (DiskGrowthSpace.monomial α hα.le m : ℂ → ℂ) := by
        ext w; exact DiskWeightedBanachSpace.smul_apply _ _ w
      rw [hcf]
      exact sumWeightedDiffComp_smul u τ n _ _ z
    calc ν z * ((m : ℝ) ^ α * ‖T (DiskGrowthSpace.monomial α hα.le m) z‖)
        = ν z * ‖T (seq m) z‖ := by
          rw [hsmul_T, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖T (seq m)‖ := DiskWeightedBanachSpace.mul_norm_apply_le_norm _ hz
      _ < ε := h1
  tfae_have 5 → 4 := by
    refine tendsto_norm_diskKernelMoebiusPow_zero_of_pos u hτ n hα fun m ↦ ?_
    refine ⟨‖T (DiskGrowthSpace.monomial α hα.le m)‖, norm_nonneg _, fun z hz ↦ ?_⟩
    have heq : sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z =
        sumWeightedDiffComp u τ n (DiskGrowthSpace.monomial α hα.le m) z :=
      sumWeightedDiffComp_congr_ball u hτ n
        (fun w hw ↦ (DiskGrowthSpace.monomial_apply_of_mem α hα.le m hw).symm) z
    rw [heq, ← hT_apply]
    exact DiskWeightedBanachSpace.mul_norm_apply_le_norm _ hz
  tfae_have 4 → 3 := by
    refine compactness_iv_imp_iii u hτ α n ?_
    obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_growth hα.le n
    refine ⟨C, hC0, fun k _ a ha i hi w hw ↦ by
      have hcongr : iteratedDeriv i (diskKernelMoebiusPow α k a) w =
          iteratedDeriv i (DiskGrowthSpace.kernelMoebiusPow hα.le k ha) w := by
        refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
        exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u' hu' ↦
          (DiskGrowthSpace.kernelMoebiusPow_apply_of_mem hα.le k ha hu').symm
      rw [hcongr]
      calc ‖iteratedDeriv i (DiskGrowthSpace.kernelMoebiusPow hα.le k ha) w‖
          ≤ C * ‖DiskGrowthSpace.kernelMoebiusPow hα.le k ha‖ *
              (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + α)) := hC _ i hi w hw
        _ ≤ C * 1 * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + α)) := by
            gcongr
            · exact Real.rpow_nonneg (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _
            · exact DiskGrowthSpace.norm_kernelMoebiusPow_le hα.le k ha
        _ = C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + α)) := by ring⟩
  tfae_have 3 ↔ 2 := (hasVanishingDiskWeightSum_iff_forall u hτ α n).symm
  tfae_have 2 → 1 := by
    intro hii
    have hu_bd := exists_bound_weight_mul_u_of_map hτ T hT_apply (DiskGrowthSpace.monomial α hα.le)
      (fun m z hz ↦ DiskGrowthSpace.monomial_apply_of_mem α hα.le m hz)
    have hb_sum := hasBoundedDiskWeightSum_of_vanishing_and_u_bd hτ α n hu_bd hii
    have hT_bdd := isBoundedDiskOperator_of_hasBoundedDiskWeightSum hu hτ α hT_apply
      (fun f ↦ f.differentiableOn)
      (fun z ↦ DiskWeightedBanachSpace.zero_apply z)
      (fun c f z ↦ DiskWeightedBanachSpace.smul_apply c f z)
      (fun _ ↦ by simp only [Metric.isBounded_iff, dist_eq_norm])
      (fun f ↦ norm_nonneg f) (fun _ h ↦ norm_eq_zero.mp h)
      (fun c f ↦ norm_smul c f) ⟨1, zero_le_one, fun x y ↦ by simpa using norm_sub_le x y⟩
      (lemma_2_deriv_bound_growth hα.le n) hb_sum
    exact compactness_ii_imp_i (X := DiskGrowthSpace α) hτ α hT_apply hT_bdd hu_bd
      (fun f g z ↦ DiskWeightedBanachSpace.sub_apply f g z)
      (fun f ↦ f.differentiableOn)
      (fun _ ↦ by simp only [Metric.isBounded_iff, dist_eq_norm])
      (fun c f ↦ norm_smul c f) ⟨1, zero_le_one, fun x y ↦ by simpa using norm_sub_le x y⟩
      (fun r hr0 hr1 ↦ by
        obtain ⟨C, hC0, hC⟩ := DiskWeightedBanachSpace.exists_norm_eval_le_on_compact
          (ν := fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α) (isCompact_closedBall (x := (0 : ℂ)) (r := r))
          (closedBall_subset_ball hr1)
        exact ⟨C, hC0, fun f z hz ↦ hC f z (by simpa [mem_closedBall_zero_iff] using hz)⟩)
      (fun f M hM_nn hf_bd _ hg_holo hg_loc ↦
        let ⟨g₀, hg₀_eq, hg₀_bd⟩ :=
          DiskGrowthSpace.exists_of_tendstoLocallyUniformlyOn hα.le hM_nn hf_bd hg_holo hg_loc
        ⟨g₀, hg₀_bd, hg₀_eq⟩)
      (lemma_2_deriv_bound_growth hα.le n) hii
  tfae_finish

/-- Theorem 2, Part (A) for $X = H^\infty(\mathbb{D})$ ($\gamma = 0$):
conditions `(i)`, `(ii)`, `(iii)`, and `(v)` are pairwise equivalent. -/
theorem theorem_2A_hInfty {ν : ℂ → ℝ} [IsDiskWeight ν] {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ)
    (T : DiskHInftySpace → DiskWeightedBanachSpace ν)
    (hT_apply : ∀ (f : DiskHInftySpace) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z) :
    List.TFAE
      [ IsCompactDiskOperator T
      , HasVanishingDiskWeightSum ν u τ 0 n
      , ∀ k ≤ n, HasVanishingDiskWeightQuotient ν u τ 0 k
      , HasVanishingMonomialWeightedNorm ν u τ 0 n ] := by
  tfae_have 1 → 4 := by
    intro hT_comp
    rw [lemma_4_compact_iff_hInfty hτ T hT_apply] at hT_comp
    obtain ⟨_, hseq⟩ := hT_comp
    have hmon_bd : ∀ m : ℕ, ‖DiskHInftySpace.monomial m‖ ≤ 1 := fun m ↦
      (DiskHInftySpace.norm_monomial m).le
    have hmon_loc : TendstoLocallyUniformlyOn
        (fun m : ℕ ↦ (DiskHInftySpace.monomial m : ℂ → ℂ)) (fun _ ↦ 0) atTop (ball (0 : ℂ) 1) := by
      have hmon0 := tendstoLocallyUniformlyOn_monomial_zero
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at hmon0 ⊢
      intro K hKsub hKcomp
      have h1 := hmon0 K hKsub hKcomp
      rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
      intro ε hε
      filter_upwards [h1 ε hε] with m hm z hz
      rw [DiskHInftySpace.monomial_apply_of_mem m (hKsub hz)]
      exact hm z hz
    have hTmon_tend := hseq DiskHInftySpace.monomial ⟨1, hmon_bd⟩ hmon_loc
    rw [Metric.tendsto_nhds] at hTmon_tend
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hTmon_tend ε hε)
    refine ⟨N, fun m hm z hz ↦ ?_⟩
    have h1 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    have heq : sumWeightedDiffComp u τ n (fun w : ℂ ↦ w ^ m) z =
        sumWeightedDiffComp u τ n (DiskHInftySpace.monomial m) z :=
      sumWeightedDiffComp_congr_ball u hτ n
        (fun w hw ↦ (DiskHInftySpace.monomial_apply_of_mem m hw).symm) z
    rw [Real.rpow_zero, one_mul, heq, ← hT_apply]
    exact (DiskWeightedBanachSpace.mul_norm_apply_le_norm _ hz).trans_lt h1
  tfae_have 4 → 3 := by
    intro hv
    have hu_bd := exists_bound_weight_mul_u_of_map hτ T hT_apply DiskHInftySpace.monomial
      (fun m z hz ↦ DiskHInftySpace.monomial_apply_of_mem m hz)
    exact compactness_hInfty_v_imp_iii hτ n hu_bd hv
  tfae_have 3 ↔ 2 := (hasVanishingDiskWeightSum_iff_forall u hτ 0 n).symm
  tfae_have 2 → 1 := by
    intro hii
    have hu_bd := exists_bound_weight_mul_u_of_map hτ T hT_apply DiskHInftySpace.monomial
      (fun m z hz ↦ DiskHInftySpace.monomial_apply_of_mem m hz)
    have hb_sum := hasBoundedDiskWeightSum_of_vanishing_and_u_bd hτ 0 n hu_bd hii
    have hT_bdd := isBoundedDiskOperator_of_hasBoundedDiskWeightSum hu hτ 0 hT_apply
      (fun f ↦ f.differentiableOn)
      (fun z ↦ DiskWeightedBanachSpace.zero_apply z)
      (fun c f z ↦ DiskWeightedBanachSpace.smul_apply c f z)
      (fun _ ↦ by simp only [Metric.isBounded_iff, dist_eq_norm])
      (fun f ↦ norm_nonneg f) (fun _ h ↦ norm_eq_zero.mp h)
      (fun c f ↦ norm_smul c f) ⟨1, zero_le_one, fun x y ↦ by simpa using norm_sub_le x y⟩
      (lemma_2_deriv_bound_hInfty n) hb_sum
    exact compactness_ii_imp_i (X := DiskHInftySpace) hτ 0 hT_apply hT_bdd hu_bd
      (fun f g z ↦ DiskWeightedBanachSpace.sub_apply f g z)
      (fun f ↦ f.differentiableOn)
      (fun _ ↦ by simp only [Metric.isBounded_iff, dist_eq_norm])
      (fun c f ↦ norm_smul c f) ⟨1, zero_le_one, fun x y ↦ by simpa using norm_sub_le x y⟩
      (fun r hr0 hr1 ↦ by
        obtain ⟨C, hC0, hC⟩ := DiskWeightedBanachSpace.exists_norm_eval_le_on_compact
          (ν := fun _ : ℂ ↦ (1 : ℝ)) (isCompact_closedBall (x := (0 : ℂ)) (r := r))
          (closedBall_subset_ball hr1)
        exact ⟨C, hC0, fun f z hz ↦ hC f z (by simpa [mem_closedBall_zero_iff] using hz)⟩)
      (fun f M hM_nn hf_bd _ hg_holo hg_loc ↦
        let ⟨g₀, hg₀_eq, hg₀_bd⟩ :=
          DiskHInftySpace.exists_of_tendstoLocallyUniformlyOn hM_nn hf_bd hg_holo hg_loc
        ⟨g₀, hg₀_bd, hg₀_eq⟩)
      (lemma_2_deriv_bound_hInfty n) hii
  tfae_finish

/-- Theorem 2, Part (B) for $X = A_\alpha^p(\mathbb{D})$ ($0 < p < \infty$,
$\alpha > -1$, $\gamma = (\alpha + 2)/p$): conditions `(i)`, `(ii)`, `(iii)`, and `(iv)` are
pairwise equivalent. -/
theorem theorem_2B_bergman {ν : ℂ → ℝ} [IsDiskWeight ν] {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ)
    (T : NormalizedWeightedBergmanSpace p α → DiskWeightedBanachSpace ν)
    (hT_apply : ∀ (f : NormalizedWeightedBergmanSpace p α) (z : ℂ),
      T f z = sumWeightedDiffComp u τ n f z) :
    List.TFAE
      [ IsCompactDiskOperator T
      , HasVanishingDiskWeightSum ν u τ ((α + 2) / p) n
      , ∀ k ≤ n, HasVanishingDiskWeightQuotient ν u τ ((α + 2) / p) k
      , HasVanishingMoebiusTestNorm ν u τ ((α + 2) / p) n ] := by
  have hK_nn : 0 ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) := by positivity
  have hX_tri : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : NormalizedWeightedBergmanSpace p α,
      ‖x - y‖ ≤ K * (‖x‖ + ‖y‖) :=
    ⟨max 2 ((2 : ℝ) ^ (1 / p - 1)), hK_nn,
      fun x y ↦ NormalizedWeightedBergmanSpace.norm_sub_le_general x 0 y |>.trans (by
        rw [sub_zero, zero_sub, NormalizedWeightedBergmanSpace.norm_neg])⟩
  have hγ_pos : 0 < (α + 2) / p := by
    have : 0 < α + 2 := by linarith
    positivity
  tfae_have 1 → 4 := by
    intro hT_comp
    rw [lemma_4_compact_iff_bergman hp hα hτ T hT_apply] at hT_comp
    obtain ⟨_, hseq⟩ := hT_comp
    intro k _ ε hε
    by_contra hnot
    push Not at hnot
    have hex : ∀ m : ℕ, ∃ a : ℂ, a ∈ ball (0 : ℂ) 1 ∧
        (1 - 1 / ((m : ℝ) + 2)) < ‖a‖ ∧
        ∃ z ∈ ball (0 : ℂ) 1,
          ε ≤ ν z * ‖sumWeightedDiffComp u τ n
            (diskKernelMoebiusPow ((α + 2) / p) k a) z‖ := by
      intro m
      have hr0 : 0 < 1 - 1 / ((m : ℝ) + 2) := by
        have : 1 / ((m : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have hr1 : 1 - 1 / ((m : ℝ) + 2) < 1 := by
        have : 0 < 1 / ((m : ℝ) + 2) := by positivity
        linarith
      exact hnot (1 - 1 / ((m : ℝ) + 2)) hr0 hr1
    choose a ha_mem ha_norm z hz_mem hz_ge using hex
    have ha_tend : Tendsto (fun m ↦ ‖a m‖) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2)) (h := fun _ ↦ 1) ?_ tendsto_const_nhds
        (fun m ↦ (ha_norm m).le) (fun m ↦ (mem_ball_zero_iff.mp (ha_mem m)).le)
      have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
          dsimp only [Function.comp_apply]; push_cast; ring
      simpa using tendsto_const_nhds.sub h0
    let seq : ℕ → NormalizedWeightedBergmanSpace p α := fun m ↦
      NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k (ha_mem m)
    have hseq_loc : TendstoLocallyUniformlyOn (fun m ↦ (seq m : ℂ → ℂ)) (fun _ ↦ 0) atTop
        (ball (0 : ℂ) 1) := by
      have h1 := tendstoLocallyUniformlyOn_diskKernelMoebiusPow_zero hγ_pos k ha_mem ha_tend
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at h1 ⊢
      intro K hKsub hKcomp
      have h2 := h1 K hKsub hKcomp
      rw [Metric.tendstoUniformlyOn_iff] at h2 ⊢
      intro δ hδ
      filter_upwards [h2 δ hδ] with m hm w hw
      dsimp only [seq]
      rw [NormalizedWeightedBergmanSpace.kernelMoebiusPow_apply_of_mem hp hα k (ha_mem m)
        (hKsub hw)]
      exact hm w hw
    have hTseq_tend := hseq seq
      ⟨1, fun m ↦ NormalizedWeightedBergmanSpace.norm_kernelMoebiusPow_le hp hα k (ha_mem m)⟩
      hseq_loc
    rw [Metric.tendsto_nhds] at hTseq_tend
    obtain ⟨m, hm⟩ := (hTseq_tend ε hε).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
    have heq : sumWeightedDiffComp u τ n (diskKernelMoebiusPow ((α + 2) / p) k (a m)) (z m) =
        sumWeightedDiffComp u τ n (seq m) (z m) :=
      sumWeightedDiffComp_congr_ball u hτ n
        (fun w hw ↦
          (NormalizedWeightedBergmanSpace.kernelMoebiusPow_apply_of_mem hp hα k (ha_mem m) hw).symm)
        (z m)
    have hle1 : ε ≤ ν (z m) * ‖T (seq m) (z m)‖ := by
      rw [hT_apply, ← heq]
      exact hz_ge m
    have hle2 : ν (z m) * ‖T (seq m) (z m)‖ ≤ ‖T (seq m)‖ :=
      DiskWeightedBanachSpace.mul_norm_apply_le_norm _ (hz_mem m)
    linarith
  tfae_have 4 → 3 := by
    refine compactness_iv_imp_iii u hτ ((α + 2) / p) n ?_
    obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_bergman hp hα n
    refine ⟨C, hC0, fun k _ a ha i hi w hw ↦ by
      have hcongr : iteratedDeriv i (diskKernelMoebiusPow ((α + 2) / p) k a) w =
          iteratedDeriv i (NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha) w := by
        refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
        exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u' hu' ↦
          (NormalizedWeightedBergmanSpace.kernelMoebiusPow_apply_of_mem hp hα k ha hu').symm
      rw [hcongr]
      calc ‖iteratedDeriv i (NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha) w‖
          ≤ C * ‖NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα k ha‖ *
              (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + (α + 2) / p)) := hC _ i hi w hw
        _ ≤ C * 1 * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + (α + 2) / p)) := by
            gcongr
            · exact Real.rpow_nonneg (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _
            · exact NormalizedWeightedBergmanSpace.norm_kernelMoebiusPow_le hp hα k ha
        _ = C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + (α + 2) / p)) := by ring⟩
  tfae_have 3 ↔ 2 := (hasVanishingDiskWeightSum_iff_forall u hτ ((α + 2) / p) n).symm
  tfae_have 2 → 1 := by
    intro hii
    have hu_bd := exists_bound_weight_mul_u_of_map hτ T hT_apply
      (NormalizedWeightedBergmanSpace.monomial p α hα)
      (fun m z hz ↦ NormalizedWeightedBergmanSpace.monomial_apply_of_mem p α hα m hz)
    have hb_sum := hasBoundedDiskWeightSum_of_vanishing_and_u_bd hτ ((α + 2) / p) n hu_bd hii
    have hT_bdd := isBoundedDiskOperator_of_hasBoundedDiskWeightSum hu hτ ((α + 2) / p) hT_apply
      (fun f ↦ f.differentiableOn)
      (fun z ↦ NormalizedWeightedBergmanSpace.zero_apply z)
      (fun c f z ↦ NormalizedWeightedBergmanSpace.smul_apply c f z)
      (fun _ ↦ NormalizedWeightedBergmanSpace.isBounded_iff)
      (fun f ↦ NormalizedWeightedBergmanSpace.norm_nonneg f)
      (fun _ h ↦ (NormalizedWeightedBergmanSpace.norm_eq_zero hp hα).mp h)
      (fun c f ↦ NormalizedWeightedBergmanSpace.norm_smul c f)
      hX_tri (lemma_2_deriv_bound_bergman hp hα n) hb_sum
    exact compactness_ii_imp_i (X := NormalizedWeightedBergmanSpace p α) hτ ((α + 2) / p)
      hT_apply hT_bdd hu_bd
      (fun f g z ↦ NormalizedWeightedBergmanSpace.sub_apply f g z)
      (fun f ↦ f.differentiableOn) (fun _ ↦ NormalizedWeightedBergmanSpace.isBounded_iff)
      (fun c f ↦ NormalizedWeightedBergmanSpace.norm_smul c f)
      hX_tri
      (fun r hr0 hr1 ↦ by
        obtain ⟨C, hC0, hC⟩ := NormalizedWeightedBergmanSpace.exists_norm_eval_le_on_compact hp hα
          (isCompact_closedBall (x := (0 : ℂ)) (r := r)) (closedBall_subset_ball hr1)
        exact ⟨C, hC0, fun f z hz ↦ hC f z (by simpa [mem_closedBall_zero_iff] using hz)⟩)
      (fun f M hM_nn hf_bd _ hg_holo hg_loc ↦
        let ⟨g₀, hg₀_eq, hg₀_bd⟩ :=
          NormalizedWeightedBergmanSpace.exists_of_tendstoLocallyUniformlyOn hp hα
            hM_nn hf_bd hg_holo hg_loc
        ⟨g₀, hg₀_bd, hg₀_eq⟩)
      (lemma_2_deriv_bound_bergman hp hα n) hii
  tfae_finish

/-- Theorem 2, Part (B) for $X = H^p(\mathbb{D})$ ($0 < p < \infty$,
$\gamma = 1/p$): conditions `(i)`, `(ii)`, `(iii)`, and `(iv)` are pairwise equivalent. -/
theorem theorem_2B_hardy {ν : ℂ → ℝ} [IsDiskWeight ν] {p : ℝ} (hp : 0 < p) [Fact (0 < p)]
    {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ)
    (T : UnitDiscHardySpace p → DiskWeightedBanachSpace ν)
    (hT_apply : ∀ (f : UnitDiscHardySpace p) (z : ℂ),
      T f z = sumWeightedDiffComp u τ n f z) :
    List.TFAE
      [ IsCompactDiskOperator T
      , HasVanishingDiskWeightSum ν u τ (1 / p) n
      , ∀ k ≤ n, HasVanishingDiskWeightQuotient ν u τ (1 / p) k
      , HasVanishingMoebiusTestNorm ν u τ (1 / p) n ] := by
  have hK_nn : 0 ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) := by positivity
  have hX_tri : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : UnitDiscHardySpace p, ‖x - y‖ ≤ K * (‖x‖ + ‖y‖) := by
    refine ⟨max 2 ((2 : ℝ) ^ (1 / p - 1)), hK_nn, fun x y ↦ ?_⟩
    rw [sub_eq_add_neg]
    calc ‖x + -y‖ ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖x‖ + ‖-y‖) :=
          UnitDiscHardySpace.norm_add_le_general x (-y)
      _ = max 2 ((2 : ℝ) ^ (1 / p - 1)) * (‖x‖ + ‖y‖) := by
          rw [UnitDiscHardySpace.norm_neg]
  have hγ_pos : 0 < 1 / p := one_div_pos.mpr hp
  tfae_have 1 → 4 := by
    intro hT_comp
    rw [lemma_4_compact_iff_hardy hp hτ T hT_apply] at hT_comp
    obtain ⟨_, hseq⟩ := hT_comp
    intro k _ ε hε
    by_contra hnot
    push Not at hnot
    have hex : ∀ m : ℕ, ∃ a : ℂ, a ∈ ball (0 : ℂ) 1 ∧
        (1 - 1 / ((m : ℝ) + 2)) < ‖a‖ ∧
        ∃ z ∈ ball (0 : ℂ) 1,
          ε ≤ ν z * ‖sumWeightedDiffComp u τ n
            (diskKernelMoebiusPow (1 / p) k a) z‖ := by
      intro m
      have hr0 : 0 < 1 - 1 / ((m : ℝ) + 2) := by
        have : 1 / ((m : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have hr1 : 1 - 1 / ((m : ℝ) + 2) < 1 := by
        have : 0 < 1 / ((m : ℝ) + 2) := by positivity
        linarith
      exact hnot (1 - 1 / ((m : ℝ) + 2)) hr0 hr1
    choose a ha_mem ha_norm z hz_mem hz_ge using hex
    have ha_tend : Tendsto (fun m ↦ ‖a m‖) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2)) (h := fun _ ↦ 1) ?_ tendsto_const_nhds
        (fun m ↦ (ha_norm m).le) (fun m ↦ (mem_ball_zero_iff.mp (ha_mem m)).le)
      have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
          dsimp only [Function.comp_apply]; push_cast; ring
      simpa using tendsto_const_nhds.sub h0
    let seq : ℕ → UnitDiscHardySpace p := fun m ↦
      UnitDiscHardySpace.kernelMoebiusPow hp k (ha_mem m)
    have hseq_loc : TendstoLocallyUniformlyOn (fun m ↦ (seq m : ℂ → ℂ)) (fun _ ↦ 0) atTop
        (ball (0 : ℂ) 1) := by
      have h1 := tendstoLocallyUniformlyOn_diskKernelMoebiusPow_zero hγ_pos k ha_mem ha_tend
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at h1 ⊢
      intro K hKsub hKcomp
      have h2 := h1 K hKsub hKcomp
      rw [Metric.tendstoUniformlyOn_iff] at h2 ⊢
      intro δ hδ
      filter_upwards [h2 δ hδ] with m hm w hw
      dsimp only [seq]
      rw [UnitDiscHardySpace.kernelMoebiusPow_apply hp k (ha_mem m) (hKsub hw)]
      exact hm w hw
    have hTseq_tend := hseq seq
      ⟨1, fun m ↦ UnitDiscHardySpace.norm_kernelMoebiusPow_le hp k (ha_mem m)⟩
      hseq_loc
    rw [Metric.tendsto_nhds] at hTseq_tend
    obtain ⟨m, hm⟩ := (hTseq_tend ε hε).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
    have heq : sumWeightedDiffComp u τ n (diskKernelMoebiusPow (1 / p) k (a m)) (z m) =
        sumWeightedDiffComp u τ n (seq m) (z m) :=
      sumWeightedDiffComp_congr_ball u hτ n
        (fun w hw ↦ (UnitDiscHardySpace.kernelMoebiusPow_apply hp k (ha_mem m) hw).symm) (z m)
    have hle1 : ε ≤ ν (z m) * ‖T (seq m) (z m)‖ := by
      rw [hT_apply, ← heq]
      exact hz_ge m
    have hle2 : ν (z m) * ‖T (seq m) (z m)‖ ≤ ‖T (seq m)‖ :=
      DiskWeightedBanachSpace.mul_norm_apply_le_norm _ (hz_mem m)
    linarith
  tfae_have 4 → 3 := by
    refine compactness_iv_imp_iii u hτ (1 / p) n ?_
    obtain ⟨C, hC0, hC⟩ := lemma_2_deriv_bound_hardy hp n
    refine ⟨C, hC0, fun k _ a ha i hi w hw ↦ by
      have hcongr : iteratedDeriv i (diskKernelMoebiusPow (1 / p) k a) w =
          iteratedDeriv i (UnitDiscHardySpace.kernelMoebiusPow hp k ha) w := by
        refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
        exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u' hu' ↦
          (UnitDiscHardySpace.kernelMoebiusPow_apply hp k ha hu').symm
      rw [hcongr]
      calc ‖iteratedDeriv i (UnitDiscHardySpace.kernelMoebiusPow hp k ha) w‖
          ≤ C * ‖UnitDiscHardySpace.kernelMoebiusPow hp k ha‖ *
              (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 1 / p)) := hC _ i hi w hw
        _ ≤ C * 1 * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 1 / p)) := by
            gcongr
            · exact Real.rpow_nonneg (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _
            · exact UnitDiscHardySpace.norm_kernelMoebiusPow_le hp k ha
        _ = C * (1 - ‖w‖ ^ 2) ^ (-((i : ℝ) + 1 / p)) := by ring⟩
  tfae_have 3 ↔ 2 := (hasVanishingDiskWeightSum_iff_forall u hτ (1 / p) n).symm
  tfae_have 2 → 1 := by
    intro hii
    have hu_bd := exists_bound_weight_mul_u_of_map hτ T hT_apply
      (UnitDiscHardySpace.monomial p)
      (fun m z hz ↦ UnitDiscHardySpace.monomial_apply_of_mem p m hz)
    have hb_sum := hasBoundedDiskWeightSum_of_vanishing_and_u_bd hτ (1 / p) n hu_bd hii
    have hT_bdd := isBoundedDiskOperator_of_hasBoundedDiskWeightSum hu hτ (1 / p) hT_apply
      (fun f ↦ f.differentiableOn)
      (fun z ↦ UnitDiscHardySpace.zero_apply z)
      (fun c f z ↦ UnitDiscHardySpace.smul_apply c f z)
      (fun _ ↦ UnitDiscHardySpace.isBounded_iff)
      (fun f ↦ UnitDiscHardySpace.norm_nonneg f)
      (fun _ h ↦ UnitDiscHardySpace.norm_eq_zero.mp h)
      (fun c f ↦ UnitDiscHardySpace.norm_smul c f)
      hX_tri (lemma_2_deriv_bound_hardy hp n) hb_sum
    exact compactness_ii_imp_i (X := UnitDiscHardySpace p) hτ (1 / p)
      hT_apply hT_bdd hu_bd
      (fun f g z ↦ UnitDiscHardySpace.sub_apply f g z)
      (fun f ↦ f.differentiableOn) (fun _ ↦ UnitDiscHardySpace.isBounded_iff)
      (fun c f ↦ UnitDiscHardySpace.norm_smul c f)
      hX_tri
      (fun r hr0 hr1 ↦ by
        obtain ⟨C, hC0, hC⟩ := UnitDiscHardySpace.exists_norm_eval_le_on_compact hp
          (isCompact_closedBall (x := (0 : ℂ)) (r := r)) (closedBall_subset_ball hr1)
        exact ⟨C, hC0, fun f z hz ↦ hC f z (by simpa [mem_closedBall_zero_iff] using hz)⟩)
      (fun f M hM_nn hf_bd _ hg_holo hg_loc ↦
        let ⟨g₀, hg₀_eq, hg₀_bd⟩ :=
          UnitDiscHardySpace.exists_of_tendstoLocallyUniformlyOn hp hM_nn hf_bd hg_holo hg_loc
        ⟨g₀, hg₀_bd, hg₀_eq⟩)
      (lemma_2_deriv_bound_hardy hp n) hii
  tfae_finish

end Papers.arxiv_2211_08845
