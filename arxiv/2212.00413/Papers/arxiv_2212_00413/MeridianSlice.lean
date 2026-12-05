/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.HolderSpaces
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equatorial Division Estimate and Spherical Meridian Slice Calculus

This module establishes **Lemma 4.2**: the sharp
$C^{k+\alpha}(\overline{B})$ bound for odd division by $x_N$ under the exact $C^1_N(\overline{B})$
hypothesis (`divLastCoordC1Last`, `memCkHolderClosedBall_divLastCoordC1Last`,
`ckHolderNorm_divLastCoordC1Last_le`), along with $C^1$-compatibility wrappers, closed-ball
$C^\alpha$ addition and Lipschitz-pullback estimates, and the clamped spherical meridian slice
integral formula (`clampedCurve_integral_representation`) used for the meridian-cutoff operator.

## Main declarations

* `Papers.arxiv_2212_00413.divLastCoordC1Last`,
  `Papers.arxiv_2212_00413.divLastCoordC1Last_eq_shrinkLastAvg`,
  `Papers.arxiv_2212_00413.memCkHolderClosedBall_divLastCoordC1Last`,
  `Papers.arxiv_2212_00413.ckHolderNorm_divLastCoordC1Last_le`.
* `Papers.arxiv_2212_00413.memCkHolderClosedBall_divLastCoord`,
  `Papers.arxiv_2212_00413.ckHolderNorm_divLastCoord_le`,
  `Papers.arxiv_2212_00413.eq_lastCoord_mul_divLastCoord`.
* `Papers.arxiv_2212_00413.memCkHolderClosedBall_divLastCoord_of_partialLastClosedBall`,
  `Papers.arxiv_2212_00413.ckHolderNorm_divLastCoord_le_partialLastClosedBall`.
* `Papers.arxiv_2212_00413.clampedCurve`, `Papers.arxiv_2212_00413.weightedMeridianGradExt`,
  `Papers.arxiv_2212_00413.exists_clampedCurve_pullback_holder_le`,
  `Papers.arxiv_2212_00413.clampedCurve_integral_representation`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 4.1
, ,  and the meridian-slice
differentiation step in Section 4.2 .

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff Interval NNReal

variable {N : ℕ}

/-! ### Norm Congruence and $C^{k+\alpha}(\overline{B})$ Bound for Division by $x_N$ -/

theorem supNormOn_congr {E : Type*} {s : Set E} {u₁ u₂ : E → ℝ} (h : Set.EqOn u₁ u₂ s) :
    supNormOn s u₁ = supNormOn s u₂ := by
  rw [supNormOn_def, supNormOn_def]
  congr 1
  exact Set.image_congr fun x hx ↦ by rw [h hx]

theorem holderSeminormOn_congr {E : Type*} [PseudoMetricSpace E] {α : ℝ} {s : Set E}
    {u₁ u₂ : E → ℝ} (h : Set.EqOn u₁ u₂ s) :
    holderSeminormOn α s u₁ = holderSeminormOn α s u₂ := by
  rw [holderSeminormOn_def, holderSeminormOn_def]
  congr 1
  ext q
  exact ⟨fun ⟨x, hx, y, hy, hxy, hq⟩ ↦ ⟨x, hx, y, hy, hxy, by rwa [← h hx, ← h hy]⟩,
    fun ⟨x, hx, y, hy, hxy, hq⟩ ↦ ⟨x, hx, y, hy, hxy, by rwa [h hx, h hy]⟩⟩

theorem holderNormOn_congr {E : Type*} [PseudoMetricSpace E] {α : ℝ} {s : Set E}
    {u₁ u₂ : E → ℝ} (h : Set.EqOn u₁ u₂ s) :
    holderNormOn α s u₁ = holderNormOn α s u₂ := by
  rw [holderNormOn_def, holderNormOn_def, supNormOn_congr h, holderSeminormOn_congr h]

private theorem holderOnWith_congr_eqOn {E : Type*} [PseudoMetricSpace E] {α K : ℝ≥0}
    {s : Set E} {u₁ u₂ : E → ℝ} (h : Set.EqOn u₁ u₂ s) (hH : HolderOnWith K α u₁ s) :
    HolderOnWith K α u₂ s := fun x hx y hy ↦ by
  rw [← h hx, ← h hy]
  exact hH x hx y hy

theorem memCkHolderClosedBall_congr {R : ℝ} {k : ℕ} {α : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ} (h : Set.EqOn u₁ u₂ (Metric.closedBall 0 R)) :
    MemCkHolderClosedBall R k α u₁ ↔ MemCkHolderClosedBall R k α u₂ := by
  have aux : ∀ {v₁ v₂ : EuclideanSpace ℝ (Fin N) → ℝ},
      Set.EqOn v₁ v₂ (Metric.closedBall 0 R) →
      MemCkHolderClosedBall R k α v₁ → MemCkHolderClosedBall R k α v₂ := by
    intro v₁ v₂ hv hmem
    rw [memCkHolderClosedBall_def] at hmem ⊢
    obtain ⟨hα0, hα1, hcd, hH⟩ := hmem
    refine ⟨hα0, hα1, hcd.congr hv.symm, fun hα γ hγ ↦ ?_⟩
    obtain ⟨K, hK⟩ := hH hα γ hγ
    exact ⟨K, holderOnWith_congr_eqOn (fun x hx ↦ multiDerivWithin_congr γ hv hx) hK⟩
  exact ⟨aux h, aux h.symm⟩

theorem ckHolderNorm_congr {R : ℝ} {k : ℕ} {α : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ} (h : Set.EqOn u₁ u₂ (Metric.closedBall 0 R)) :
    ckHolderNorm R k α u₁ = ckHolderNorm R k α u₂ := by
  rw [ckHolderNorm_def, ckHolderNorm_def]
  congr 1
  · refine Finset.sum_congr rfl fun γ _ ↦
      supNormOn_congr fun x hx ↦ multiDerivWithin_congr γ h hx
  · split_ifs
    · refine Finset.sum_congr rfl fun γ _ ↦
        holderSeminormOn_congr fun x hx ↦ multiDerivWithin_congr γ h hx
    · rfl

/-- Faithful quotient of **Lemma 4.2**: $v(x) / x_N$ for $x_N \ne 0$,
and $\partial_{x_N} v(x', 0)$ (via `partialLastClosedBall`) for $x_N = 0$. -/
def divLastCoordC1Last (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if lastCoord hN x = 0 then partialLastClosedBall hN v x else v x / lastCoord hN x

theorem divLastCoordC1Last_def (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    divLastCoordC1Last hN v x =
      if lastCoord hN x = 0 then partialLastClosedBall hN v x else v x / lastCoord hN x := by rfl

/-- Pointwise factorization $v(x) = x_N \cdot \omega(x)$ on $\overline{B}$ for
`divLastCoordC1Last`. -/
theorem eq_lastCoord_mul_divLastCoordC1Last (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    v x = lastCoord hN x * divLastCoordC1Last hN v x := by
  rw [divLastCoordC1Last_def]
  split_ifs with h0
  · rw [h0, zero_mul, hv_eq x hx h0]
  · exact (mul_div_cancel₀ (v x) h0).symm

/-- **1D FTC representation for `divLastCoordC1Last`** (`main.tex` lines 1422–1429): under only
$v \in C^1_N(\overline{B})$ (`MemC1LastClosedBall`) and $v = 0$ on $\{x_N = 0\}$,
$\omega(x) = \int_0^1 \partial_{x_N} v(x', t x_N)\,dt$ for all $x \in \overline{B}$. -/
theorem divLastCoordC1Last_eq_shrinkLastAvg (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : MemC1LastClosedBall hN v)
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    divLastCoordC1Last hN v x = shrinkLastAvg hN (partialLastClosedBall hN v) x := by
  rw [divLastCoordC1Last_def, shrinkLastAvg_def]
  split_ifs with h0
  · have hconst : ∀ t : ℝ, shrinkLastCLM hN t x = x := fun t ↦ by
      rw [shrinkLastCLM_apply, h0, mul_zero, ← h0, equatorialJoin_equatorialProj_lastCoord]
    simp_rw [hconst]
    simp
  · set a : ℝ := lastCoord hN x
    let φ : ℝ → ℝ := fun t ↦ v (equatorialJoin (equatorialProj x) (t * a))
    have hnorm : ‖equatorialProj x‖ ^ 2 + a ^ 2 ≤ 1 := by
      rw [← norm_sq_eq_equatorialProj_add_lastCoord hN]
      exact (sq_le_one_iff₀ (norm_nonneg x)).mpr (by simpa [mem_closedBall_zero_iff] using hx)
    have hmaps : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        equatorialJoin (equatorialProj x) (t * a) ∈ Metric.closedBall 0 1 := fun t ht ↦ by
      rw [equatorialJoin_mem_closedBall_iff hN zero_le_one, one_pow]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith [sq_nonneg a]
    have hmaps_open : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        equatorialJoin (equatorialProj x) (t * a) ∈ Metric.ball 0 1 := fun t ht ↦ by
      rw [equatorialJoin_mem_ball_iff hN zero_lt_one, one_pow]
      have ha_pos : 0 < a ^ 2 := sq_pos_of_ne_zero h0
      have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      nlinarith
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      ((memC1LastClosedBall_def hN v).mp hv).1.comp (continuous_equatorialJoin.comp
        (continuous_const.prodMk (continuous_id.mul continuous_const))).continuousOn hmaps
    have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt φ
          (a * partialLastClosedBall hN v (equatorialJoin (equatorialProj x) (t * a))) t := by
      intro t ht
      set y := equatorialJoin (equatorialProj x) (t * a)
      have hy : y ∈ Metric.ball 0 1 := hmaps_open t ht
      have hshift : ∀ s : ℝ,
          equatorialJoin (equatorialProj x) (s * a) = y + ((s - t) * a) • eLast hN := by
        intro s
        refine PiLp.ext fun i ↦ ?_
        dsimp only [y]
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, equatorialJoin_def, equatorialJoin_def]
        by_cases hi : i = lastIdx hN
        · subst hi
          have hl : ¬ (lastIdx hN).1 < N - 1 := by rw [lastIdx_val]; omega
          change (if h : (lastIdx hN).1 < N - 1 then (equatorialProj x) ⟨_, h⟩ else s * a) =
            (if h : (lastIdx hN).1 < N - 1 then (equatorialProj x) ⟨_, h⟩ else t * a) +
              (s - t) * a * eLast hN (lastIdx hN)
          simp only [hl, ↓reduceDIte, eLast_apply_lastIdx, mul_one]
          ring
        · have hlt : i.1 < N - 1 := by
            have : i.1 ≠ (lastIdx hN).1 := fun h ↦ hi (Fin.ext h)
            rw [lastIdx_val] at this; omega
          change (if h : i.1 < N - 1 then (equatorialProj x) ⟨i.1, h⟩ else s * a) =
            (if h : i.1 < N - 1 then (equatorialProj x) ⟨i.1, h⟩ else t * a) +
              (s - t) * a * eLast hN i
          simp only [hlt, ↓reduceDIte, eLast_apply_ne hN hi, mul_zero, add_zero]
      have hφ_eq : φ = (fun u : ℝ ↦ v (y + u • eLast hN)) ∘ (fun s : ℝ ↦ (s - t) * a) := by
        funext s; exact congrArg v (hshift s)
      have hlin : HasDerivAt (fun s : ℝ ↦ (s - t) * a) a t := by
        simpa using ((hasDerivAt_id t).sub_const t).mul_const a
      have hv_deriv : HasDerivAt (fun u : ℝ ↦ v (y + u • eLast hN))
          (partialLastClosedBall hN v y) 0 := by
        rw [partialLastClosedBall_of_mem_ball hN v hy]
        exact (((memC1LastClosedBall_def hN v).mp hv).2.1 y hy).hasDerivAt
      have hz : (t - t) * a = 0 := by ring
      rw [← hz] at hv_deriv
      have hcomp := hv_deriv.comp t hlin
      rw [mul_comm] at hcomp
      rwa [hφ_eq]
    have hint_cont : ContinuousOn
        (fun t : ℝ ↦ a * partialLastClosedBall hN v (equatorialJoin (equatorialProj x) (t * a)))
        (Set.Icc 0 1) :=
      continuousOn_const.mul ((continuousOn_partialLastClosedBall hN hv).comp
        (continuous_equatorialJoin.comp
          (continuous_const.prodMk (continuous_id.mul continuous_const))).continuousOn hmaps)
    have hftc : ∫ t in (0 : ℝ)..1,
        a * partialLastClosedBall hN v (equatorialJoin (equatorialProj x) (t * a)) =
          φ 1 - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_cont hφ_deriv
        (hint_cont.intervalIntegrable_of_Icc zero_le_one)
    have hφ0 : φ 0 = 0 := by
      refine hv_eq _ (hmaps 0 (left_mem_Icc.mpr zero_le_one)) ?_
      simp [lastCoord_equatorialJoin]
    have hφ1 : φ 1 = v x := by
      simp [φ, one_mul, a, equatorialJoin_equatorialProj_lastCoord]
    rw [hφ0, hφ1, sub_zero, intervalIntegral.integral_const_mul, mul_comm] at hftc
    simp_rw [shrinkLastCLM_apply]
    exact (eq_div_of_mul_eq h0 hftc).symm

/-- Regularity of `shrinkLastAvg` in $C^{k+\alpha}(\overline{B})$: if
$G \in C^{k+\alpha}(\overline{B})$, then $x \mapsto \int_0^1 G(x', t x_N)\,dt$ belongs to
$C^{k+\alpha}(\overline{B})$. -/
theorem memCkHolderClosedBall_shrinkLastAvg (hN : 1 ≤ N) {k : ℕ} {α : ℝ}
    {G : EuclideanSpace ℝ (Fin N) → ℝ} (hG : MemCkHolderClosedBall 1 k α G) :
    MemCkHolderClosedBall 1 k α (shrinkLastAvg hN G) := by
  obtain ⟨hα0, hα1, hcd_G, hH_G⟩ := (memCkHolderClosedBall_def 1 k α _).mp hG
  rw [memCkHolderClosedBall_def]
  refine ⟨hα0, hα1, contDiffOn_shrinkLastAvg hN k hcd_G, fun hα γ hγ ↦ ?_⟩
  obtain ⟨K, hK⟩ := hH_G hα γ hγ
  exact ⟨K, holderOnWith_multiDerivWithin_shrinkLastAvg hN k ⟨α, hα.le⟩ hcd_G
    (mem_multiIndicesEq.mp hγ).le hK⟩

/-- Sharp constant-$1$ operator bound $|\text{shrinkLastAvg } G|_{k+\alpha,\overline{B}} \le
|G|_{k+\alpha,\overline{B}}$. -/
theorem ckHolderNorm_shrinkLastAvg_le (hN : 1 ≤ N) {k : ℕ} {α : ℝ}
    {G : EuclideanSpace ℝ (Fin N) → ℝ} (hG : MemCkHolderClosedBall 1 k α G) :
    ckHolderNorm 1 k α (shrinkLastAvg hN G) ≤ ckHolderNorm 1 k α G := by
  obtain ⟨_, _, hcd_G, hH_G⟩ := (memCkHolderClosedBall_def 1 k α _).mp hG
  rw [ckHolderNorm_def, ckHolderNorm_def]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun γ hγ ↦ ?_
    have hord : multiOrder γ ≤ k := mem_multiIndicesLe.mp hγ
    have hbdd := bddAbove_abs_image_of_continuousOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
      (continuousOn_multiDerivWithin γ hord one_pos hcd_G)
    exact supNormOn_le_of_forall (supNormOn_nonneg _ _) fun x hx ↦
      abs_multiDerivWithin_shrinkLastAvg_le hN k hcd_G hord
        (fun y hy ↦ abs_le_supNormOn hbdd hy) hx
  · split_ifs with hα
    · refine Finset.sum_le_sum fun γ hγ ↦ ?_
      have hord : multiOrder γ ≤ k := (mem_multiIndicesEq.mp hγ).le
      let g := multiDerivWithin γ G (Metric.closedBall 0 1)
      have hHg := holderOnWith_holderSeminormOn (α := ⟨α, hα.le⟩) hα (hH_G hα γ hγ)
      have hHavg := holderOnWith_multiDerivWithin_shrinkLastAvg hN k ⟨α, hα.le⟩ hcd_G hord hHg
      exact (holderSeminormOn_le_of_holderOnWith hHavg).trans_eq
        (Real.coe_toNNReal _ (holderSeminormOn_nonneg _ _ g))
    · exact le_rfl

/-- **Lemma 4.2** (`lem:om-estimate0`, `main.tex` lines 1402–1437), regularity part: if
$v \in C^1_N(\overline{B})$ vanishes on $\{x_N = 0\}$ and
$\partial_{x_N} v \in C^{k+\alpha}(\overline{B})$, then $\omega = \text{divLastCoordC1Last } hN\, v$
belongs to $C^{k+\alpha}(\overline{B})$. -/
theorem memCkHolderClosedBall_divLastCoordC1Last (hN : 1 ≤ N) {k : ℕ} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : MemC1LastClosedBall hN v)
    (hv_ext : MemCkHolderClosedBall 1 k α (partialLastClosedBall hN v))
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0) :
    MemCkHolderClosedBall 1 k α (divLastCoordC1Last hN v) := by
  have heq : Set.EqOn (divLastCoordC1Last hN v) (shrinkLastAvg hN (partialLastClosedBall hN v))
      (Metric.closedBall 0 1) := fun _ hx ↦ divLastCoordC1Last_eq_shrinkLastAvg hN hv hv_eq hx
  exact (memCkHolderClosedBall_congr heq).mpr (memCkHolderClosedBall_shrinkLastAvg hN hv_ext)

/-- **Lemma 4.2** (`lem:om-estimate0`, `main.tex` lines 1402–1437), norm bound: under the exact
hypotheses of Lemma 4.2, $|\omega|_{k+\alpha,\overline{B}} \le
|\partial_{x_N} v|_{k+\alpha,\overline{B}}$. -/
theorem ckHolderNorm_divLastCoordC1Last_le (hN : 1 ≤ N) {k : ℕ} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : MemC1LastClosedBall hN v)
    (hv_ext : MemCkHolderClosedBall 1 k α (partialLastClosedBall hN v))
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0) :
    ckHolderNorm 1 k α (divLastCoordC1Last hN v) ≤
      ckHolderNorm 1 k α (partialLastClosedBall hN v) := by
  have heq : Set.EqOn (divLastCoordC1Last hN v) (shrinkLastAvg hN (partialLastClosedBall hN v))
      (Metric.closedBall 0 1) := fun _ hx ↦ divLastCoordC1Last_eq_shrinkLastAvg hN hv hv_eq hx
  rw [ckHolderNorm_congr heq]
  exact ckHolderNorm_shrinkLastAvg_le hN hv_ext

/-- Pointwise factorization $v(x) = x_N \cdot (v(x) / x_N)$ across all of $\overline{B}$, including
the equatorial hyperplane $\{x_N = 0\}$ where $v$ vanishes. -/
theorem eq_lastCoord_mul_divLastCoord (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    v x = lastCoord hN x * divLastCoord hN v x := by
  rw [divLastCoord_def]
  split_ifs with h0
  · rw [h0, zero_mul, hv_eq x hx h0]
  · exact (mul_div_cancel₀ (v x) h0).symm

/-- If $v \in C(\overline{B}) \cap C^1(B)$ vanishes on $\{x_N = 0\}$ and $\partial_{x_N} v \in
C^{k+\alpha}(\overline{B})$, then the smooth quotient $\omega = v / x_N$ belongs to
$C^{k+\alpha}(\overline{B})$. -/
theorem memCkHolderClosedBall_divLastCoord (hN : 1 ≤ N) {k : ℕ} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (Metric.closedBall 0 1))
    (hv_cd1 : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hv_ext : MemCkHolderClosedBall 1 k α (partialLastExt hN v))
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0) :
    MemCkHolderClosedBall 1 k α (divLastCoord hN v) := by
  obtain ⟨hα0, hα1, hcd_ext, hH_ext⟩ := (memCkHolderClosedBall_def 1 k α _).mp hv_ext
  rw [memCkHolderClosedBall_def]
  refine ⟨hα0, hα1, contDiffOn_divLastCoord hN k hv_cont hv_cd1 hcd_ext hv_eq, fun hα γ hγ ↦ ?_⟩
  obtain ⟨K, hK⟩ := hH_ext hα γ hγ
  exact ⟨K, holderOnWith_multiDerivWithin_divLastCoord hN k ⟨α, hα.le⟩
    hv_cont hv_cd1 hcd_ext hv_eq (mem_multiIndicesEq.mp hγ).le hK⟩

/-- Sharp constant-$1$ operator bound $|v / x_N|_{k+\alpha,\overline{B}} \le
|\partial_{x_N} v|_{k+\alpha,\overline{B}}$ for functions vanishing on $\{x_N = 0\}$. -/
theorem ckHolderNorm_divLastCoord_le (hN : 1 ≤ N) {k : ℕ} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (Metric.closedBall 0 1))
    (hv_cd1 : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hv_ext : MemCkHolderClosedBall 1 k α (partialLastExt hN v))
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0) :
    ckHolderNorm 1 k α (divLastCoord hN v) ≤
      ckHolderNorm 1 k α (partialLastExt hN v) := by
  obtain ⟨_, _, hcd_ext, hH_ext⟩ := (memCkHolderClosedBall_def 1 k α _).mp hv_ext
  rw [ckHolderNorm_def, ckHolderNorm_def]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun γ hγ ↦ ?_
    have hord : multiOrder γ ≤ k := mem_multiIndicesLe.mp hγ
    have hbdd := bddAbove_abs_image_of_continuousOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
      (continuousOn_multiDerivWithin γ hord one_pos hcd_ext)
    exact supNormOn_le_of_forall (supNormOn_nonneg _ _) fun x hx ↦
      abs_multiDerivWithin_divLastCoord_le hN k hv_cont hv_cd1 hcd_ext hv_eq hord
        (fun y hy ↦ abs_le_supNormOn hbdd hy) hx
  · split_ifs with hα
    · refine Finset.sum_le_sum fun γ hγ ↦ ?_
      have hord : multiOrder γ ≤ k := (mem_multiIndicesEq.mp hγ).le
      let g := multiDerivWithin γ (partialLastExt hN v) (Metric.closedBall 0 1)
      have hHg := holderOnWith_holderSeminormOn (α := ⟨α, hα.le⟩) hα (hH_ext hα γ hγ)
      have hHdiv := holderOnWith_multiDerivWithin_divLastCoord hN k ⟨α, hα.le⟩
        hv_cont hv_cd1 hcd_ext hv_eq hord hHg
      exact (holderSeminormOn_le_of_holderOnWith hHdiv).trans_eq
        (Real.coe_toNNReal _ (holderSeminormOn_nonneg _ _ g))
    · exact le_rfl

/-- Closed-ball $C^1$ wrapper for `memCkHolderClosedBall_divLastCoord` expressed in terms of
`partialLastClosedBall`. -/
theorem memCkHolderClosedBall_divLastCoord_of_partialLastClosedBall (hN : 1 ≤ N) {k : ℕ} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cd1 : ContDiffOn ℝ 1 v (Metric.closedBall 0 1))
    (hv_ext : MemCkHolderClosedBall 1 k α (partialLastClosedBall hN v))
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0) :
    MemCkHolderClosedBall 1 k α (divLastCoord hN v) :=
  memCkHolderClosedBall_divLastCoord hN hv_cd1.continuousOn (hv_cd1.mono ball_subset_closedBall)
    ((memCkHolderClosedBall_congr (memC1LastClosedBall_of_contDiffOn hN hv_cd1).2).mp hv_ext) hv_eq

/-- Closed-ball $C^1$ wrapper for `ckHolderNorm_divLastCoord_le` expressed in terms of
`partialLastClosedBall`. -/
theorem ckHolderNorm_divLastCoord_le_partialLastClosedBall (hN : 1 ≤ N) {k : ℕ} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cd1 : ContDiffOn ℝ 1 v (Metric.closedBall 0 1))
    (hv_ext : MemCkHolderClosedBall 1 k α (partialLastClosedBall hN v))
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN x = 0 → v x = 0) :
    ckHolderNorm 1 k α (divLastCoord hN v) ≤
      ckHolderNorm 1 k α (partialLastClosedBall hN v) := by
  have heq := (memC1LastClosedBall_of_contDiffOn hN hv_cd1).2
  rw [ckHolderNorm_congr heq]
  exact ckHolderNorm_divLastCoord_le hN hv_cd1.continuousOn (hv_cd1.mono ball_subset_closedBall)
    ((memCkHolderClosedBall_congr heq).mp hv_ext) hv_eq

/-! ### Clamped Spherical Meridian Slice and Boundary Integral Formula -/

theorem memCkHolderClosedBall_zero_add {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 0 α u) (hv : MemCkHolderClosedBall 1 0 α v) :
    MemCkHolderClosedBall 1 0 α (fun x ↦ u x + v x) ∧
      holderNormOn α (Metric.closedBall 0 1) (fun x ↦ u x + v x) ≤
        holderNormOn α (Metric.closedBall 0 1) u +
          holderNormOn α (Metric.closedBall 0 1) v := by
  obtain ⟨Ku, hKu⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hu
  obtain ⟨Kv, hKv⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hv
  have hcpt := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
  have hu_b := bddAbove_abs_image_of_continuousOn hcpt (hKu.continuousOn hα0)
  have hv_b := bddAbove_abs_image_of_continuousOn hcpt (hKv.continuousOn hα0)
  have hadd : HolderOnWith ((Ku : ℝ) + Kv).toNNReal ⟨α, hα0.le⟩
      (fun x ↦ u x + v x) (Metric.closedBall 0 1) :=
    holderOnWith_of_forall_abs_sub_le (by positivity) fun x hx y hy ↦ by
      rw [show u x + v x - (u y + v y) = (u x - u y) + (v x - v y) by ring, add_mul]
      exact (abs_add_le _ _).trans (add_le_add
        (by simpa [Real.dist_eq] using hKu.dist_le hx hy)
        (by simpa [Real.dist_eq] using hKv.dist_le hx hy))
  refine ⟨(memCkHolderClosedBall_zero_iff hα0 hα1).mpr ⟨_, hadd⟩, ?_⟩
  rw [holderNormOn_def, holderNormOn_def, holderNormOn_def]
  have h1 := supNormOn_add_le hu_b hv_b
  have h2 : holderSeminormOn α (Metric.closedBall 0 1) (fun x ↦ u x + v x) ≤
      holderSeminormOn α (Metric.closedBall 0 1) u +
        holderSeminormOn α (Metric.closedBall 0 1) v :=
    holderSeminormOn_add_le (α := ⟨α, hα0.le⟩) hα0 ⟨Ku, hKu⟩ ⟨Kv, hKv⟩
  linarith

theorem exists_lipschitz_Icc_of_contDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∃ M ≥ 0, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |ψ s - ψ t| ≤ M * |s - t| := by
  have hd_cont : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hbdd : BddAbove ((fun t ↦ ‖deriv ψ t‖) '' Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hd_cont.continuousOn.norm).bddAbove
  let M : ℝ := max (0 : ℝ) (sSup ((fun t ↦ ‖deriv ψ t‖) '' Set.Icc (-1 : ℝ) 1))
  refine ⟨M, le_max_left _ _, fun s hs t ht ↦ ?_⟩
  have hdiff : Differentiable ℝ ψ := (contDiff_one_iff_deriv.mp hψ).1
  have hbound : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ‖deriv ψ z‖ ≤ M := fun z hz ↦
    (le_csSup hbdd ⟨z, hz, rfl⟩).trans (le_max_right (0 : ℝ) _)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := M)
    (fun z _ ↦ hdiff z) hbound (convex_Icc (-1 : ℝ) 1) ht hs
  simpa only [Real.norm_eq_abs] using hmvt

@[reducible]
private def cutoffChiBump : ContDiffBump (0 : ℝ) :=
  ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩

/-- Auxiliary smooth cutoff equal to $1$ on $[-3/4, 3/4]$ and vanishing outside $(-7/8, 7/8)$,
used to extend the meridian curve smoothly across $\mathbb{R}$. -/
def cutoffChi (t : ℝ) : ℝ := cutoffChiBump t

theorem contDiff_cutoffChi : ContDiff ℝ (⊤ : ℕ∞) cutoffChi :=
  cutoffChiBump.contDiff

theorem cutoffChi_eq_one_of_abs_le {t : ℝ} (ht : |t| ≤ 3 / 4) : cutoffChi t = 1 :=
  cutoffChiBump.one_of_mem_closedBall (by simpa [cutoffChiBump, Real.dist_eq] using ht)

theorem cutoffChi_mul_abs_le (t : ℝ) : |cutoffChi t * t| ≤ 7 / 8 := by
  by_cases ht : 7 / 8 ≤ |t|
  · have hz : cutoffChi t = 0 :=
      cutoffChiBump.zero_of_le_dist (by simpa [cutoffChiBump, Real.dist_eq] using ht)
    rw [hz, zero_mul, abs_zero]
    norm_num
  · have ht' : |t| < 7 / 8 := not_le.mp ht
    have h0 : 0 ≤ cutoffChi t := cutoffChiBump.nonneg
    have h1 : cutoffChi t ≤ 1 := cutoffChiBump.le_one
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul h1 ht'.le (abs_nonneg t) zero_le_one).trans_eq (one_mul _)

theorem one_sub_cutoffChi_mul_sq_ge (t : ℝ) :
    15 / 64 ≤ 1 - (cutoffChi t * t) ^ 2 := by
  have hsq : (cutoffChi t * t) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (cutoffChi_mul_abs_le t)
  linarith

/-- Spherical meridian curve $t \mapsto (\sqrt{1 - t^2}\,e_1', t) \in \mathbb{R}^N$. -/
def meridianCurve (hN : 2 ≤ N) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  equatorialJoin (Real.sqrt (1 - t ^ 2) • eFirstEq hN) t

/-- Globally smooth clamped meridian curve $t \mapsto \xi(\chi(t)\,t)$ agreeing with
`meridianCurve hN` on $[-3/4, 3/4]$ and mapping all of $\mathbb{R}$ into $\mathcal{S}$. -/
def clampedCurve (hN : 2 ≤ N) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  meridianCurve hN (cutoffChi t * t)

/-- Weighted directional derivative $x_N (\nabla_{x'} \phi(x) \cdot e_1')$ extended continuously
to $\overline{B}$. -/
def weightedMeridianGradExt (hN : 2 ≤ N) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ j : Fin (N - 1), eFirstEq hN j * weightedEqGradExt (N := N) (by omega) ϕ j x

theorem equatorialCircleLift_eq_meridianCurve (hN : 2 ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) :
    equatorialCircleLift hN x = meridianCurve hN (lastCoord (N := N) (by omega) x) := by
  rw [equatorialCircleLift_def]; rfl

private theorem equatorialJoin_zero_eq_sum_single (v' : EuclideanSpace ℝ (Fin (N - 1))) :
    equatorialJoin (N := N) v' 0 =
      ∑ j : Fin (N - 1), (v' j) • EuclideanSpace.single ⟨j.1, by omega⟩ 1 := by
  refine PiLp.ext fun i ↦ ?_
  rw [equatorialJoin_def]
  change (if h : i.1 < N - 1 then v' ⟨i.1, h⟩ else 0) =
    (∑ j : Fin (N - 1), (v' j) • EuclideanSpace.single (⟨j.1, by omega⟩ : Fin N) (1 : ℝ)) i
  by_cases hlt : i.1 < N - 1
  · rw [dite_eq_left_of_eq_true (eq_true hlt)]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨i.1, hlt⟩]
    · have heq : (⟨i.1, by omega⟩ : Fin N) = i := Fin.ext rfl
      simp [heq]
    · intro j _ hne
      have hne' : i ≠ ⟨j.1, by omega⟩ := fun h ↦ hne (Fin.ext (congrArg Fin.val h).symm)
      simp [hne']
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [dite_eq_right_of_eq_false (eq_false hlt)]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i ≠ ⟨j.1, by omega⟩ := fun h ↦ hlt (by
      have := congrArg Fin.val h; dsimp at this; omega)
    simp [hne]

private theorem equatorialJoin_zero_one_eq_eLast (hN1 : 1 ≤ N) :
    equatorialJoin (N := N) 0 1 = eLast hN1 := by
  refine PiLp.ext fun i ↦ ?_
  rw [equatorialJoin_def]
  by_cases hi : i = lastIdx hN1
  · subst hi
    have hnlt : ¬ (lastIdx hN1).1 < N - 1 := by rw [lastIdx_val]; omega
    change (if h : (lastIdx hN1).1 < N - 1 then (0 : EuclideanSpace ℝ (Fin (N - 1))) ⟨_, h⟩
      else (1 : ℝ)) = eLast hN1 (lastIdx hN1)
    rw [dite_eq_right_of_eq_false (eq_false hnlt), eLast_apply_lastIdx]
  · have hlt : i.1 < N - 1 := by
      have : i.1 ≠ (lastIdx hN1).1 := fun h ↦ hi (Fin.ext h)
      rw [lastIdx_val] at this; omega
    change (if h : i.1 < N - 1 then (0 : EuclideanSpace ℝ (Fin (N - 1))) ⟨i.1, h⟩
      else (1 : ℝ)) = eLast hN1 i
    rw [dite_eq_left_of_eq_true (eq_true hlt), eLast_apply_ne hN1 hi]; rfl

private theorem meridianCurve_eq_add (hN : 2 ≤ N) (t : ℝ) :
    meridianCurve hN t = Real.sqrt (1 - t ^ 2) • equatorialJoin (N := N) (eFirstEq hN) 0 +
      t • eLast (N := N) (by omega) := by
  have h1 : Real.sqrt (1 - t ^ 2) • equatorialJoin (N := N) (eFirstEq hN) 0 =
      equatorialJoin (N := N) (Real.sqrt (1 - t ^ 2) • eFirstEq hN) 0 := by
    rw [← equatorialJoin_smul, mul_zero]
  have h2 : t • eLast (N := N) (by omega) = equatorialJoin (N := N) 0 t := by
    rw [← equatorialJoin_zero_one_eq_eLast (by omega), ← equatorialJoin_smul, smul_zero, mul_one]
  rw [h1, h2, ← equatorialJoin_add, add_zero, zero_add]; rfl

theorem norm_meridianCurve (hN : 2 ≤ N) {t : ℝ} (ht : |t| ≤ 1) : ‖meridianCurve hN t‖ = 1 := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, meridianCurve,
    norm_sq_equatorialJoin (by omega), norm_smul, norm_eFirstEq, mul_one, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (sub_nonneg.mpr hsq)]; ring

theorem clampedCurve_eq_meridianCurve_of_abs_le (hN : 2 ≤ N) {t : ℝ} (ht : |t| ≤ 3 / 4) :
    clampedCurve hN t = meridianCurve hN t := by
  rw [clampedCurve, cutoffChi_eq_one_of_abs_le ht, one_mul]

theorem clampedCurve_mem_closedBall (hN : 2 ≤ N) (t : ℝ) :
    clampedCurve hN t ∈ Metric.closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, clampedCurve,
    norm_meridianCurve hN ((cutoffChi_mul_abs_le t).trans (by norm_num))]

theorem contDiff_clampedSqrt :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.sqrt (1 - (cutoffChi t * t) ^ 2)) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ 1 - (cutoffChi t * t) ^ 2) :=
    contDiff_const.sub ((contDiff_cutoffChi.mul contDiff_id).pow 2)
  refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
  have hpos : 1 - (cutoffChi t * t) ^ 2 ≠ 0 := by linarith [one_sub_cutoffChi_mul_sq_ge t]
  exact ((Real.contDiffAt_sqrt hpos).of_le le_top).comp t hs.contDiffAt

theorem continuous_clampedCurve (hN : 2 ≤ N) :
    Continuous (clampedCurve hN) := by
  have hfun : clampedCurve hN = fun t ↦
      Real.sqrt (1 - (cutoffChi t * t) ^ 2) • equatorialJoin (N := N) (eFirstEq hN) 0 +
        (cutoffChi t * t) • eLast (N := N) (by omega) :=
    funext fun t ↦ meridianCurve_eq_add hN (cutoffChi t * t)
  rw [hfun]
  exact (contDiff_clampedSqrt.continuous.smul continuous_const).add
    ((contDiff_cutoffChi.continuous.mul continuous_id).smul continuous_const)

theorem memCkHolderClosedBall_weightedMeridianGradExt (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ϕ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hϕ_eq : ∀ j : Fin (N - 1), MemCkHolderClosedBall 1 0 α
      (weightedEqGradExt (N := N) (by omega) ϕ j)) :
    MemCkHolderClosedBall 1 0 α (weightedMeridianGradExt hN ϕ) ∧
      holderNormOn α (Metric.closedBall 0 1) (weightedMeridianGradExt hN ϕ) ≤
        weightedEqGradHolderNorm (N := N) (by omega) α ϕ := by
  have hN1 : 1 ≤ N := by omega
  let S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  have hterm : ∀ j : Fin (N - 1),
      MemCkHolderClosedBall 1 0 α (fun x ↦ eFirstEq hN j * weightedEqGradExt hN1 ϕ j x) ∧
        holderNormOn α S (fun x ↦ eFirstEq hN j * weightedEqGradExt hN1 ϕ j x) ≤
          holderNormOn α S (weightedEqGradExt hN1 ϕ j) := by
    intro j
    obtain ⟨Kj, hKj⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp (hϕ_eq j)
    have hc_le : |eFirstEq hN j| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (eFirstEq hN) j).trans_eq (norm_eFirstEq hN)
    have hsm : HolderOnWith (|eFirstEq hN j| * (Kj : ℝ)).toNNReal ⟨α, hα0.le⟩
        (fun x ↦ eFirstEq hN j * weightedEqGradExt hN1 ϕ j x) S :=
      holderOnWith_of_forall_abs_sub_le (by positivity) fun x hx y hy ↦ by
        rw [← mul_sub, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hKj.dist_le hx hy)
          (abs_nonneg _)
    have hsn : holderSeminormOn α S (fun x ↦ eFirstEq hN j * weightedEqGradExt hN1 ϕ j x) =
        |eFirstEq hN j| * holderSeminormOn α S (weightedEqGradExt hN1 ϕ j) :=
      holderSeminormOn_smul (α := ⟨α, hα0.le⟩) hα0 (eFirstEq hN j) ⟨Kj, hKj⟩
    refine ⟨(memCkHolderClosedBall_zero_iff hα0 hα1).mpr ⟨_, hsm⟩, ?_⟩
    rw [holderNormOn_def, holderNormOn_def, supNormOn_smul, hsn, ← mul_add]
    exact mul_le_of_le_one_left
      (add_nonneg (supNormOn_nonneg _ _) (holderSeminormOn_nonneg _ _ _)) hc_le
  have hsum : ∀ A : Finset (Fin (N - 1)),
      MemCkHolderClosedBall 1 0 α
        (fun x ↦ ∑ j ∈ A, eFirstEq hN j * weightedEqGradExt hN1 ϕ j x) ∧
      holderNormOn α S (fun x ↦ ∑ j ∈ A, eFirstEq hN j * weightedEqGradExt hN1 ϕ j x) ≤
        ∑ j ∈ A, holderNormOn α S (weightedEqGradExt hN1 ϕ j) := by
    intro A
    classical
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨(memCkHolderClosedBall_zero_iff hα0 hα1).mpr ⟨0, ?_⟩, ?_⟩
      · intro x _ y _; simp
      · rw [holderNormOn_def, supNormOn_zero, holderSeminormOn_const, add_zero]
    | insert j A hj ih =>
      simp_rw [Finset.sum_insert hj]
      obtain ⟨hm1, hb1⟩ := hterm j
      obtain ⟨hm2, hb2⟩ := ih
      obtain ⟨hm, hb⟩ := memCkHolderClosedBall_zero_add hα0 hα1 hm1 hm2
      exact ⟨hm, hb.trans (add_le_add hb1 hb2)⟩
  rw [weightedEqGradHolderNorm_def]
  exact hsum Finset.univ

theorem exists_clampedCurve_pullback_holder_le (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K ≥ 1, ∀ F : EuclideanSpace ℝ (Fin N) → ℝ,
      MemCkHolderClosedBall 1 0 α F →
      MemCkHolderClosedBall 1 0 α
        (fun x ↦ F (clampedCurve hN (lastCoord (N := N) (by omega) x))) ∧
        holderNormOn α (Metric.closedBall 0 1)
          (fun x ↦ F (clampedCurve hN (lastCoord (N := N) (by omega) x))) ≤
          K * holderNormOn α (Metric.closedBall 0 1) F := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Lq, hLq0, hLq⟩ := exists_lipschitz_Icc_of_contDiff
    (contDiff_clampedSqrt.of_le (by norm_num))
  obtain ⟨Ls, hLs0, hLs⟩ := exists_lipschitz_Icc_of_contDiff
    ((contDiff_cutoffChi.mul contDiff_id).of_le (by norm_num))
  let L : ℝ := max 1 (Lq + Ls)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLα1 : 1 ≤ L ^ α := Real.one_le_rpow hL1 hα0.le
  refine ⟨L ^ α, hLα1, fun F hF ↦ ?_⟩
  obtain ⟨KF, hKF⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hF
  have hF_b := bddAbove_abs_image_of_continuousOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) (hKF.continuousOn hα0)
  let G : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ F (clampedCurve hN (lastCoord hN1 x))
  have heq_norm : ‖equatorialJoin (N := N) (eFirstEq hN) 0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_equatorialJoin hN1, norm_eFirstEq]
    norm_num
  have hdist_curve : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
      dist (clampedCurve hN (lastCoord hN1 x))
        (clampedCurve hN (lastCoord hN1 y)) ≤ L * dist x y := by
    intro x hx y hy
    set tx := lastCoord hN1 x
    set ty := lastCoord hN1 y
    have htx : tx ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp ((abs_lastCoord_le_norm hN1 x).trans (by simpa [mem_closedBall_zero_iff] using hx))
    have hty : ty ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp ((abs_lastCoord_le_norm hN1 y).trans (by simpa [mem_closedBall_zero_iff] using hy))
    have hlc : |tx - ty| ≤ dist x y := by
      dsimp only [tx, ty]
      rw [← lastCoordCLM_apply, ← lastCoordCLM_apply, ← map_sub, lastCoordCLM_apply, dist_eq_norm]
      exact abs_lastCoord_le_norm hN1 (x - y)
    rw [dist_eq_norm, clampedCurve, clampedCurve, meridianCurve_eq_add hN, meridianCurve_eq_add hN]
    let e₀ := equatorialJoin (N := N) (eFirstEq hN) 0
    have hsub : (Real.sqrt (1 - (cutoffChi tx * tx) ^ 2) • e₀ +
          (cutoffChi tx * tx) • eLast hN1) -
        (Real.sqrt (1 - (cutoffChi ty * ty) ^ 2) • e₀ +
          (cutoffChi ty * ty) • eLast hN1) =
        (Real.sqrt (1 - (cutoffChi tx * tx) ^ 2) -
          Real.sqrt (1 - (cutoffChi ty * ty) ^ 2)) • e₀ +
        (cutoffChi tx * tx - cutoffChi ty * ty) • eLast hN1 := by
      simp [sub_smul]; abel
    rw [hsub]
    calc ‖(Real.sqrt (1 - (cutoffChi tx * tx) ^ 2) -
            Real.sqrt (1 - (cutoffChi ty * ty) ^ 2)) • e₀ +
          (cutoffChi tx * tx - cutoffChi ty * ty) • eLast hN1‖
        ≤ ‖(Real.sqrt (1 - (cutoffChi tx * tx) ^ 2) -
            Real.sqrt (1 - (cutoffChi ty * ty) ^ 2)) • e₀‖ +
          ‖(cutoffChi tx * tx - cutoffChi ty * ty) • eLast hN1‖ := norm_add_le _ _
      _ = |Real.sqrt (1 - (cutoffChi tx * tx) ^ 2) -
            Real.sqrt (1 - (cutoffChi ty * ty) ^ 2)| +
          |cutoffChi tx * tx - cutoffChi ty * ty| := by
          simp [e₀, norm_smul, heq_norm, Real.norm_eq_abs]
      _ ≤ Lq * |tx - ty| + Ls * |tx - ty| := add_le_add (hLq tx htx ty hty) (hLs tx htx ty hty)
      _ = (Lq + Ls) * |tx - ty| := by ring
      _ ≤ L * |tx - ty| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      _ ≤ L * dist x y := mul_le_mul_of_nonneg_left hlc (by linarith)
  have hHG : HolderOnWith
      (L ^ α * holderSeminormOn α (Metric.closedBall 0 1) F).toNNReal
      ⟨α, hα0.le⟩ G (Metric.closedBall 0 1) :=
    holderOnWith_of_forall_abs_sub_le
      (mul_nonneg (by positivity) (holderSeminormOn_nonneg _ _ _)) fun x hx y hy ↦ by
        have h1 : |G x - G y| ≤ holderSeminormOn α (Metric.closedBall 0 1) F *
            dist (clampedCurve hN (lastCoord hN1 x))
              (clampedCurve hN (lastCoord hN1 y)) ^ α :=
          abs_sub_le_holderSeminormOn (α := ⟨α, hα0.le⟩) hα0 ⟨KF, hKF⟩
            (clampedCurve_mem_closedBall hN (lastCoord hN1 x))
            (clampedCurve_mem_closedBall hN (lastCoord hN1 y))
        have h2 : dist (clampedCurve hN (lastCoord hN1 x))
            (clampedCurve hN (lastCoord hN1 y)) ^ α ≤ L ^ α * dist x y ^ α := by
          rw [← Real.mul_rpow (by linarith) dist_nonneg]
          exact Real.rpow_le_rpow dist_nonneg (hdist_curve x hx y hy) hα0.le
        calc |G x - G y|
            ≤ holderSeminormOn α (Metric.closedBall 0 1) F *
                (L ^ α * dist x y ^ α) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (holderSeminormOn_nonneg _ _ _))
          _ = (L ^ α * holderSeminormOn α (Metric.closedBall 0 1) F) * dist x y ^ α := by ring
  have hsup : supNormOn (Metric.closedBall 0 1) G ≤
      L ^ α * supNormOn (Metric.closedBall 0 1) F :=
    (supNormOn_le_of_forall (supNormOn_nonneg _ _) fun x _ ↦
      abs_le_supNormOn hF_b (clampedCurve_mem_closedBall hN _)).trans
      (le_mul_of_one_le_left (supNormOn_nonneg _ _) hLα1)
  have hsemi : holderSeminormOn α (Metric.closedBall 0 1) G ≤
      L ^ α * holderSeminormOn α (Metric.closedBall 0 1) F :=
    (holderSeminormOn_le_of_holderOnWith hHG).trans_eq
      (Real.coe_toNNReal _ (mul_nonneg (by positivity) (holderSeminormOn_nonneg _ _ _)))
  refine ⟨(memCkHolderClosedBall_zero_iff hα0 hα1).mpr ⟨_, hHG⟩, ?_⟩
  rw [holderNormOn_def, holderNormOn_def]
  linarith

private theorem hasDerivAt_scaled_meridianCurve (hN : 2 ≤ N) {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht : |t| ≤ 3 / 4)
    {ϕ : EuclideanSpace ℝ (Fin N) → ℝ} (hϕ_cd : ContDiffOn ℝ 1 ϕ (Metric.ball 0 1)) :
    HasDerivAt (fun s : ℝ ↦ ϕ (r • meridianCurve hN s))
      (r * partialLastIntExt (N := N) (by omega) ϕ (r • meridianCurve hN t) -
        (1 / Real.sqrt (1 - t ^ 2)) *
          weightedMeridianGradExt hN ϕ (r • meridianCurve hN t)) t := by
  have hN1 : 1 ≤ N := by omega
  have hpos : 0 < 1 - t ^ 2 := by
    have hsq : t ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg t) (by norm_num)).mpr ht
    linarith
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2))
      (-t / Real.sqrt (1 - t ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (0 - (2 : ℝ) * t ^ (2 - 1)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
    exact ((Real.hasDerivAt_sqrt hpos.ne').comp t h1).congr_deriv
      (by field_simp [Real.sqrt_ne_zero'.mpr hpos]; ring)
  let e₀ : EuclideanSpace ℝ (Fin N) := equatorialJoin (N := N) (eFirstEq hN) 0
  have hcurve : HasDerivAt (fun s : ℝ ↦ r • meridianCurve hN s)
      (r • ((-t / Real.sqrt (1 - t ^ 2)) • e₀ + (1 : ℝ) • eLast hN1)) t := by
    have hfun : (fun s : ℝ ↦ r • meridianCurve hN s) = fun s ↦
        r • (Real.sqrt (1 - s ^ 2) • e₀ + s • eLast hN1) :=
      funext fun s ↦ congrArg (r • ·) (meridianCurve_eq_add hN s)
    rw [hfun]
    exact ((hsqrt.smul_const e₀).add ((hasDerivAt_id t).smul_const (eLast hN1))).const_smul r
  have hy_ball : r • meridianCurve hN t ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le,
      norm_meridianCurve hN (ht.trans (by norm_num)), mul_one]
    exact hr1
  have hdiff : DifferentiableAt ℝ ϕ (r • meridianCurve hN t) :=
    (hϕ_cd.differentiableOn one_ne_zero _ hy_ball).differentiableAt (isOpen_ball.mem_nhds hy_ball)
  refine (hdiff.hasFDerivAt.comp_hasDerivAt t hcurve).congr_deriv ?_
  have hlast : lastCoord hN1 (r • meridianCurve hN t) = r * t := by
    rw [← lastCoordCLM_apply, map_smul, lastCoordCLM_apply, smul_eq_mul, meridianCurve,
      lastCoord_equatorialJoin]
  have hext_last : partialLastIntExt hN1 ϕ (r • meridianCurve hN t) =
      fderiv ℝ ϕ (r • meridianCurve hN t) (eLast hN1) := by
    rw [partialLastIntExt_def, closedBallExt_of_mem_ball _ hy_ball]
  have hext_eq : weightedMeridianGradExt hN ϕ (r • meridianCurve hN t) =
      (r * t) * fderiv ℝ ϕ (r • meridianCurve hN t) e₀ := by
    dsimp only [weightedMeridianGradExt, e₀]
    rw [equatorialJoin_zero_eq_sum_single (eFirstEq hN), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [weightedEqGradExt_def, closedBallExt_of_mem_ball _ hy_ball, hlast, map_smul, smul_eq_mul]
    ring
  rw [hext_last, hext_eq, map_smul, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, one_mul]
  ring

/-- Fundamental-theorem integral representation of $\phi \circ \xi$ along $[-3/4, 3/4]$ obtained by
passing to the radial limit $r \to 1^-$ from the open unit ball $B$. -/
theorem clampedCurve_integral_representation (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ϕ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hϕ0 : MemCkHolderClosedBall 1 0 α ϕ)
    (hϕ_cd : ContDiffOn ℝ 1 ϕ (Metric.ball 0 1))
    (hϕ_last : MemCkHolderClosedBall 1 0 α (partialLastIntExt (N := N) (by omega) ϕ))
    (hϕ_eq : ∀ j : Fin (N - 1), MemCkHolderClosedBall 1 0 α
      (weightedEqGradExt (N := N) (by omega) ϕ j))
    {t : ℝ} (ht : t ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) :
    ϕ (clampedCurve hN t) - ϕ (clampedCurve hN 0) =
      ∫ s in (0 : ℝ)..t,
        (partialLastIntExt (N := N) (by omega) ϕ (clampedCurve hN s) -
          (1 / Real.sqrt (1 - (cutoffChi s * s) ^ 2)) *
            weightedMeridianGradExt hN ϕ (clampedCurve hN s)) := by
  have hN1 : 1 ≤ N := by omega
  let F₁ := partialLastIntExt hN1 ϕ
  let F₂ := weightedMeridianGradExt hN ϕ
  let g₁ : ℝ → ℝ := fun s ↦
    F₁ (clampedCurve hN s) - (1 / Real.sqrt (1 - (cutoffChi s * s) ^ 2)) * F₂ (clampedCurve hN s)
  obtain ⟨hF₂_mem, _⟩ := memCkHolderClosedBall_weightedMeridianGradExt hN hα0 hα1 hϕ_eq
  obtain ⟨K₁, hK₁⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hϕ_last
  obtain ⟨K₂, hK₂⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hF₂_mem
  obtain ⟨K₀, hK₀⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hϕ0
  have hF₁_b := bddAbove_abs_image_of_continuousOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) (hK₁.continuousOn hα0)
  set M₁ : ℝ := supNormOn (Metric.closedBall 0 1) F₁
  have hg₁_cont : Continuous g₁ :=
    ((hK₁.continuousOn hα0).comp_continuous (continuous_clampedCurve hN)
      (clampedCurve_mem_closedBall hN)).sub
      ((continuous_const.div contDiff_clampedSqrt.continuous fun s ↦
        Real.sqrt_ne_zero'.mpr (by linarith [one_sub_cutoffChi_mul_sq_ge s])).mul
        ((hK₂.continuousOn hα0).comp_continuous (continuous_clampedCurve hN)
          (clampedCurve_mem_closedBall hN)))
  let rad : ℕ → ℝ := fun n ↦ 1 - 1 / (((n + 1 : ℕ) : ℝ) + 1)
  have hrad_pos : ∀ n : ℕ, 0 < rad n := fun n ↦ by
    dsimp only [rad]
    have : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith)
    linarith
  have hrad_lt : ∀ n : ℕ, rad n < 1 := fun n ↦ by
    dsimp only [rad]; have : 0 < 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
    linarith
  have hrad_tend : Tendsto rad atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [rad] using tendsto_const_nhds.sub (h0.comp (tendsto_add_atTop_nat 1))
  have huIcc_sub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (-3 / 4 : ℝ) (3 / 4) :=
    uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht
  let G : ℕ → ℝ → ℝ := fun n s ↦
    rad n * F₁ (rad n • meridianCurve hN s) -
      (1 / Real.sqrt (1 - s ^ 2)) * F₂ (rad n • meridianCurve hN s)
  have hcont_G_Icc : ∀ n : ℕ, ContinuousOn (G n) (Set.Icc (-3 / 4 : ℝ) (3 / 4)) := fun n ↦ by
    have hmap : ∀ s ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4),
        rad n • meridianCurve hN s ∈ Metric.closedBall 0 1 := fun s hs ↦ by
      have hs_abs : |s| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hrad_pos n).le,
        norm_meridianCurve hN (hs_abs.trans (by norm_num)), mul_one]
      exact (hrad_lt n).le
    have hmc : Continuous (fun s ↦ rad n • meridianCurve hN s) := by
      have hfun : (fun s ↦ rad n • meridianCurve hN s) = fun s ↦
          rad n • (Real.sqrt (1 - s ^ 2) • equatorialJoin (N := N) (eFirstEq hN) 0 +
            s • eLast hN1) := funext fun s ↦ congrArg (rad n • ·) (meridianCurve_eq_add hN s)
      rw [hfun]; fun_prop
    have hsq_cont : Continuous (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) := by fun_prop
    refine (continuousOn_const.mul ((hK₁.continuousOn hα0).comp hmc.continuousOn hmap)).sub ?_
    refine (continuousOn_const.div hsq_cont.continuousOn
      fun s hs ↦ Real.sqrt_ne_zero'.mpr ?_).mul ((hK₂.continuousOn hα0).comp hmc.continuousOn hmap)
    have hs_abs : |s| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    have hsq : s ^ 2 ≤ (3 / 4 : ℝ) ^ 2 :=
      (sq_abs s).symm.trans_le ((sq_le_sq₀ (abs_nonneg s) (by norm_num)).mpr hs_abs)
    linarith
  have hftc : ∀ n : ℕ, ∫ s in (0 : ℝ)..t, G n s =
      ϕ (rad n • meridianCurve hN t) - ϕ (rad n • meridianCurve hN 0) := fun n ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hasDerivAt_scaled_meridianCurve hN (hrad_pos n) (hrad_lt n)
        (abs_le.mpr ⟨by linarith [(huIcc_sub hs).1], (huIcc_sub hs).2⟩) hϕ_cd)
      (((hcont_G_Icc n).mono huIcc_sub).intervalIntegrable)
  have htend_rhs : Tendsto (fun n : ℕ ↦
      ϕ (rad n • meridianCurve hN t) - ϕ (rad n • meridianCurve hN 0))
      atTop (𝓝 (ϕ (clampedCurve hN t) - ϕ (clampedCurve hN 0))) := by
    have hpt : ∀ s : ℝ, |s| ≤ 3 / 4 →
        Tendsto (fun n : ℕ ↦ ϕ (rad n • meridianCurve hN s)) atTop
          (𝓝 (ϕ (clampedCurve hN s))) := fun s hs ↦ by
      rw [clampedCurve_eq_meridianCurve_of_abs_le hN hs]
      have hsm : Tendsto (fun n : ℕ ↦ rad n • meridianCurve hN s) atTop
          (𝓝 (meridianCurve hN s)) := by
        simpa [one_smul] using hrad_tend.smul_const (meridianCurve hN s)
      have hmem_s : meridianCurve hN s ∈ Metric.closedBall 0 1 := by
        rw [mem_closedBall_zero_iff, norm_meridianCurve hN (hs.trans (by norm_num))]
      refine ((hK₀.continuousOn hα0) _ hmem_s).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsm
          (Filter.Eventually.of_forall fun n ↦ ?_))
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hrad_pos n).le,
        norm_meridianCurve hN (hs.trans (by norm_num)), mul_one]
      exact (hrad_lt n).le
    exact (hpt t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).sub (hpt 0 (by norm_num))
  have htend_lhs : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, G n s)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, g₁ s)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let err : ℕ → ℝ := fun n ↦
      ((1 - rad n) * M₁ + ((K₁ : ℝ) + 4 * (K₂ : ℝ)) * (1 - rad n) ^ α) * |t|
    have herr_tend : Tendsto err atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - rad n) atTop (𝓝 ((1 : ℝ) - 1)) :=
        tendsto_const_nhds.sub hrad_tend
      rw [sub_self] at h1
      have h2 : Tendsto (fun n : ℕ ↦ (1 - rad n) ^ α) atTop (𝓝 0) := by
        simpa [Real.zero_rpow hα0.ne'] using h1.rpow_const (Or.inr hα0.le)
      simpa [err] using ((h1.mul_const M₁).add (tendsto_const_nhds.mul h2)).mul_const |t|
    filter_upwards [(Metric.tendsto_nhds.mp herr_tend) ε hε] with n hn
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      (((hcont_G_Icc n).mono huIcc_sub).intervalIntegrable) (hg₁_cont.intervalIntegrable 0 t),
      ← Real.norm_eq_abs]
    have hpt_bound : ∀ s ∈ Set.uIoc (0 : ℝ) t,
        ‖G n s - g₁ s‖ ≤
          (1 - rad n) * M₁ + ((K₁ : ℝ) + 4 * (K₂ : ℝ)) * (1 - rad n) ^ α := fun s hs ↦ by
      have hsI := huIcc_sub (Set.uIoc_subset_uIcc hs)
      have hs_abs : |s| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [hsI.1], hsI.2⟩
      dsimp only [G, g₁]
      rw [clampedCurve_eq_meridianCurve_of_abs_le hN hs_abs,
        cutoffChi_eq_one_of_abs_le hs_abs, one_mul, Real.norm_eq_abs]
      let z := meridianCurve hN s
      let y := rad n • z
      have hz_norm : ‖z‖ = 1 := norm_meridianCurve hN (hs_abs.trans (by norm_num))
      have hy_mem : y ∈ Metric.closedBall 0 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hrad_pos n).le, hz_norm,
          mul_one]
        exact (hrad_lt n).le
      have hz_mem : z ∈ Metric.closedBall 0 1 := by rw [mem_closedBall_zero_iff, hz_norm]
      have hyz_dist : dist y z = 1 - rad n := by
        have hsub : y - z = (rad n - 1) • z := by change rad n • z - z = _; module
        rw [dist_eq_norm, hsub, norm_smul, hz_norm, mul_one, Real.norm_eq_abs,
          abs_of_neg (by linarith [hrad_lt n])]
        ring
      have hF₁_diff : |F₁ y - F₁ z| ≤ (K₁ : ℝ) * (1 - rad n) ^ α := by
        have hd := hK₁.dist_le hy_mem hz_mem; rwa [Real.dist_eq, hyz_dist] at hd
      have hF₂_diff : |F₂ y - F₂ z| ≤ (K₂ : ℝ) * (1 - rad n) ^ α := by
        have hd := hK₂.dist_le hy_mem hz_mem; rwa [Real.dist_eq, hyz_dist] at hd
      have hF₁_sup : |F₁ y| ≤ M₁ := abs_le_supNormOn hF₁_b hy_mem
      have hinv_le : 1 / Real.sqrt (1 - s ^ 2) ≤ 4 := by
        have hsq : s ^ 2 ≤ (3 / 4 : ℝ) ^ 2 :=
          (sq_abs s).symm.trans_le ((sq_le_sq₀ (abs_nonneg s) (by norm_num)).mpr hs_abs)
        have hsqrt_ge : (1 / 4 : ℝ) ≤ Real.sqrt (1 - s ^ 2) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          exact Real.sqrt_le_sqrt (by linarith)
        exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) hsqrt_ge).trans_eq
          (by norm_num)
      change |(rad n * F₁ y - 1 / Real.sqrt (1 - s ^ 2) * F₂ y) -
          (F₁ z - 1 / Real.sqrt (1 - s ^ 2) * F₂ z)| ≤ _
      rw [show (rad n * F₁ y - 1 / Real.sqrt (1 - s ^ 2) * F₂ y) -
          (F₁ z - 1 / Real.sqrt (1 - s ^ 2) * F₂ z) =
          (rad n - 1) * F₁ y + (F₁ y - F₁ z) -
            (1 / Real.sqrt (1 - s ^ 2)) * (F₂ y - F₂ z) by ring]
      have hterm1 : |(rad n - 1) * F₁ y| ≤ (1 - rad n) * M₁ := by
        rw [abs_mul, abs_of_neg (by linarith [hrad_lt n]), neg_sub]
        exact mul_le_mul_of_nonneg_left hF₁_sup (by linarith [hrad_lt n])
      have hterm3 : |(1 / Real.sqrt (1 - s ^ 2)) * (F₂ y - F₂ z)| ≤
          4 * ((K₂ : ℝ) * (1 - rad n) ^ α) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul hinv_le hF₂_diff (abs_nonneg _) (by norm_num)
      have habs1 := abs_sub_le ((rad n - 1) * F₁ y + (F₁ y - F₁ z)) 0
        ((1 / Real.sqrt (1 - s ^ 2)) * (F₂ y - F₂ z))
      have habs2 := abs_add_le ((rad n - 1) * F₁ y) (F₁ y - F₁ z)
      simp only [sub_zero, zero_sub, abs_neg] at habs1
      linarith
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bound
    rw [sub_zero] at hint_le
    have herr_nonneg : 0 ≤ err n := by
      dsimp only [err]
      have h1 : 0 ≤ 1 - rad n := by linarith [hrad_lt n]
      have h2 : 0 ≤ M₁ := supNormOn_nonneg _ _
      have h3 : 0 ≤ (1 - rad n) ^ α := Real.rpow_nonneg h1 α
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nonneg] at hn
    exact lt_of_le_of_lt hint_le hn
  exact tendsto_nhds_unique htend_rhs (htend_lhs.congr fun n ↦ hftc n)

end Papers.arxiv_2212_00413
