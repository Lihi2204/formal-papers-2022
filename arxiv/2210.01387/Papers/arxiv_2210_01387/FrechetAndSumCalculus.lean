module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suprova Ghosh, Debdas Ghosh, "Generalized
   Hukuhara Weak Subdifferential and its Application on Identifying Optimality Conditions for
   Nonsmooth Interval-valued Functions", arXiv:2210.01387 (v1), https://arxiv.org/abs/2210.01387.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_01387.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fréchet Differentiability, Sum Rules, and Stationary Conditions

Formalization of Section 3 (Part B) of `arXiv:2210.01387v1` (`Version9.tex`), covering:
* Counterexamples and local/global forms for `gH`-Fréchet differentiability vs. `gH`-weak
  subdifferentiability.
* Counterexamples (quadratic and width-mismatch) and sufficient conditions (pure real-valued and
  matching width-difference orientation) for the `gH`-weak subdifferential sum rule.
* Necessary optimality conditions for sums and single `gH`-Fréchet differentiable IVFs,
  linearization comparison, and the unconditional supremum characterization at weak efficient
  points.

## Main declarations

* `Papers.arxiv_2210_01387.not_mem_ghWeakSubdiff_of_hasGHFrechetDerivAt`
* `Papers.arxiv_2210_01387.mem_ghWeakSubdiff_ball_of_hasGHFrechetDerivAt`
* `Papers.arxiv_2210_01387.mem_ghWeakSubdiff_of_hasGHFrechetDerivAt_of_support`
* `Papers.arxiv_2210_01387.not_ghWeakSubdiff_sum_subset_quadratic`
* `Papers.arxiv_2210_01387.not_ghWeakSubdiff_sum_subset_width`
* `Papers.arxiv_2210_01387.ghWeakSubdiff_sum_subset_pure`
* `Papers.arxiv_2210_01387.ghWeakSubdiff_sum_subset_same_width_dir`
* `Papers.arxiv_2210_01387.not_neg_frechet_mem_ghWeakSubdiff_sum`
* `Papers.arxiv_2210_01387.neg_frechet_mem_ghWeakSubdiff_sum_ball`
* `Papers.arxiv_2210_01387.neg_frechet_mem_ghWeakSubdiff_sum_of_upper_support`
* `Papers.arxiv_2210_01387.eq_zero_of_hasGHFrechetDerivAt_of_isWeakEfficientPoint`
* `Papers.arxiv_2210_01387.ivDot_eq_zero_of_isWeakEfficientPoint`
* `Papers.arxiv_2210_01387.not_isWeakEfficientPoint_of_ivDot_eq_zero`
* `Papers.arxiv_2210_01387.isWeakEfficientPoint_of_ivDot_eq_zero_of_support`
* `Papers.arxiv_2210_01387.not_ghWeakSubdiff_nonempty_iff_linearization`
* `Papers.arxiv_2210_01387.not_ghWeakSubdiff_linearization_eq`
* `Papers.arxiv_2210_01387.ghWeakSubdiff_subset_linearization`
* `Papers.arxiv_2210_01387.ghWeakSubdiff_eq_linearization_of_support`
* `Papers.arxiv_2210_01387.ghWeakSubdiff_eq_linearization_of_exact`
* `Papers.arxiv_2210_01387.isExtSup_ghWeakSubdiff_zero_of_isWeakEfficientPoint`

## Source correspondence

* `Version9.tex`:
  * Fréchet derivative to weak subdifferential inclusion (Theorem 5)
  * Sum rule inclusion (Theorem 6)
  * Necessary condition for weak efficiency of a sum (Theorem 7)
  * Stationary optimality condition for `gH`-Fréchet differentiable IVFs (Theorem 8)
  * Linearization comparison (Theorem 9)
  * Supremum characterization at weak efficient point (Theorem 10)
-/

public section

namespace Papers.arxiv_2210_01387

open Filter Set Topology

/-! ### Private calculus and interval-order helpers -/

private lemma abs_apply_le_norm {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |h i| ≤ ‖h‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h i

private lemma sq_apply_le_norm_sq {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (h i) ^ 2 ≤ ‖h‖ ^ 2 := by
  have habs := abs_le.mp (abs_apply_le_norm h i)
  nlinarith [habs.1, habs.2, norm_nonneg h]

private lemma hasGHFrechetDerivAt_pure_zero_of_sq
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf0 : f 0 = 0)
    {C : ℝ} (hbdd : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)), |f h| ≤ C * ‖h‖ ^ 2) :
    HasGHFrechetDerivAt (fun y ↦ NonemptyInterval.pure (f y)) 0 univ 0 := by
  rw [hasGHFrechetDerivAt_def]
  refine ⟨mem_univ 0, isOpen_univ, ?_⟩
  have hlim_zero : Tendsto (fun h : EuclideanSpace ℝ (Fin 1) ↦ C * ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : EuclideanSpace ℝ (Fin 1) ↦ C * ‖h‖) (𝓝 0)
        (𝓝 (C * ‖(0 : EuclideanSpace ℝ (Fin 1))‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    simpa [norm_zero, mul_zero] using h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero ?_ ?_
  · filter_upwards with h
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg h)) (NonemptyInterval.norm_nonneg _)
  · filter_upwards [nhdsWithin_le_nhds hbdd, self_mem_nhdsWithin] with h hh (hh0 : h ≠ 0)
    simp only [zero_add, hf0, NonemptyInterval.markovSub_pure, sub_zero, ivDot_zero_right,
      NonemptyInterval.markovSub_zero, NonemptyInterval.norm_pure]
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    calc ‖h‖⁻¹ * |f h| ≤ ‖h‖⁻¹ * (C * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hpos.le)
      _ = C * (‖h‖⁻¹ * ‖h‖) * ‖h‖ := by ring
      _ = C * 1 * ‖h‖ := by rw [inv_mul_cancel₀ hpos.ne']
      _ = C * ‖h‖ := by ring

private lemma hasGHFrechetDerivAt_pure_sq :
    HasGHFrechetDerivAt
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure ((y 0) ^ 2)) 0 univ 0 := by
  refine hasGHFrechetDerivAt_pure_zero_of_sq (C := 1) (by simp) ?_
  filter_upwards with h
  rw [abs_sq, one_mul]
  exact sq_apply_le_norm_sq h 0

private lemma hasGHFrechetDerivAt_pure_neg_sq :
    HasGHFrechetDerivAt
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure (-(y 0) ^ 2)) 0 univ 0 := by
  refine hasGHFrechetDerivAt_pure_zero_of_sq (C := 1) (by simp) ?_
  filter_upwards with h
  rw [abs_neg, abs_sq, one_mul]
  exact sq_apply_le_norm_sq h 0

private lemma ivDot_pure_fun {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (g : Fin n → ℝ) :
    ivDot v (fun i ↦ NonemptyInterval.pure (g i)) =
      NonemptyInterval.pure (∑ i : Fin n, v i * g i) := by
  rw [ivDot_def]
  simp only [NonemptyInterval.smul_pure]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
    ext <;> simp

private lemma ivDot_single_one {n : ℕ} (i : Fin n) (G : Fin n → NonemptyInterval ℝ) :
    ivDot (EuclideanSpace.single i (1 : ℝ)) G = G i := by
  simp [ivDot_def, PiLp.single_apply]

private lemma compLe_markovSub_neg_of_compLe_add {A₁ A₂ B₁ B₂ : NonemptyInterval ℝ}
    (h : NonemptyInterval.compLe (A₁ + A₂) (B₁ + B₂)) :
    NonemptyInterval.compLe (NonemptyInterval.markovSub ((-1 : ℝ) • B₁) ((-1 : ℝ) • A₁))
      (NonemptyInterval.markovSub B₂ A₂) := by
  rw [neg_one_smul_markovSub, NonemptyInterval.neg_one_smul, ← NonemptyInterval.markovSub_comm_neg]
  rw [NonemptyInterval.compLe_def, NonemptyInterval.toProd_add, NonemptyInterval.toProd_add,
    Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add] at h
  rw [NonemptyInterval.compLe_def, NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub,
    NonemptyInterval.fst_markovSub, NonemptyInterval.snd_markovSub]
  exact ⟨min_le_min (by linarith [h.1]) (by linarith [h.2]),
    max_le_max (by linarith [h.1]) (by linarith [h.2])⟩

private lemma tendsto_line_markovSub_of_hasGHFrechetDerivAt {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (hderiv : HasGHFrechetDerivAt Φ G Y u)
    (v : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • NonemptyInterval.markovSub (Φ (u + t • v)) (Φ u))
      (𝓝[>] 0) (𝓝 (ivDot v G)) := by
  have hm := ((hasGHFrechetDerivAt_iff_hasMarkovFDerivAt Φ G Y u).mp hderiv).2.2
  have hline := hm.hasMarkovLineDerivAt v
  rw [NonemptyInterval.hasMarkovLineDerivAt_def,
    NonemptyInterval.hasMarkovDerivAt_iff_tendsto_add_zero] at hline
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • NonemptyInterval.markovSub (Φ (u + t • v)) (Φ u))
      (𝓝[≠] 0) (𝓝 (ivDot v G)) := by
    simpa only [zero_add, _root_.zero_smul, add_zero, ← ivDot_def] using hline
  exact hlim.mono_left (nhdsGT_le_nhdsNE 0)

private lemma compLe_zero_ivDot_of_hasGHFrechetDerivAt_of_isWeakEfficientPoint {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (hderiv : HasGHFrechetDerivAt Ψ G Y u)
    (heff : IsWeakEfficientPoint Ψ Y u) (v : EuclideanSpace ℝ (Fin n)) :
    NonemptyInterval.compLe 0 (ivDot v G) := by
  rw [hasGHFrechetDerivAt_def] at hderiv
  rw [isWeakEfficientPoint_def] at heff
  have hlim := tendsto_line_markovSub_of_hasGHFrechetDerivAt
    ((hasGHFrechetDerivAt_def Ψ G Y u).mpr hderiv) v
  have hcont_line : ContinuousAt (fun t : ℝ ↦ u + t • v) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hev_Y : ∀ᶠ t in 𝓝[>] (0 : ℝ), u + t • v ∈ Y := by
    have htend : Tendsto (fun t : ℝ ↦ u + t • v) (𝓝[>] 0) (𝓝 u) := by
      have h0 : u + (0 : ℝ) • v = u := by simp
      exact (h0 ▸ hcont_line.tendsto).mono_left nhdsWithin_le_nhds
    exact htend (hderiv.2.1.mem_nhds hderiv.1)
  have hev_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      NonemptyInterval.compLe 0 (t⁻¹ • NonemptyInterval.markovSub (Ψ (u + t • v)) (Ψ u)) := by
    filter_upwards [hev_Y, self_mem_nhdsWithin] with t htY (htpos : 0 < t)
    have h0 := (compLe_iff_zero_compLe_markovSub _ _).mp (heff.2 (u + t • v) htY)
    have hsmul := compLe_smul_of_nonneg (inv_nonneg.mpr htpos.le) h0
    simpa [NonemptyInterval.smul_zero] using hsmul
  exact (isClosed_compLe_right 0).mem_of_tendsto hlim hev_le

private lemma compLe_ivDot_of_mem_ghWeakSubdiff {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (hderiv : HasGHFrechetDerivAt Ψ G Y u)
    {p : (Fin n → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c}}
    (hp : p ∈ ghWeakSubdiff Ψ Y u) (z : EuclideanSpace ℝ (Fin n)) :
    NonemptyInterval.compLe
      (NonemptyInterval.markovSub (ivDot z p.1) (NonemptyInterval.pure (p.2.1 * ‖z‖)))
      (ivDot z G) := by
  have hd := (hasGHFrechetDerivAt_def Ψ G Y u).mp hderiv
  have hlim := tendsto_line_markovSub_of_hasGHFrechetDerivAt hderiv z
  have hcont_line : ContinuousAt (fun t : ℝ ↦ u + t • z) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hev_Y : ∀ᶠ t in 𝓝[>] (0 : ℝ), u + t • z ∈ Y := by
    have htend : Tendsto (fun t : ℝ ↦ u + t • z) (𝓝[>] 0) (𝓝 u) := by
      have h0 : u + (0 : ℝ) • z = u := by simp
      exact (h0 ▸ hcont_line.tendsto).mono_left nhdsWithin_le_nhds
    exact htend (hd.2.1.mem_nhds hd.1)
  let L : NonemptyInterval ℝ :=
    NonemptyInterval.markovSub (ivDot z p.1) (NonemptyInterval.pure (p.2.1 * ‖z‖))
  have hev_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      NonemptyInterval.compLe L (t⁻¹ • NonemptyInterval.markovSub (Ψ (u + t • z)) (Ψ u)) := by
    filter_upwards [hev_Y, self_mem_nhdsWithin] with t htY (htpos : 0 < t)
    have hmem := (mem_ghWeakSubdiff Ψ Y u p).mp hp (u + t • z) htY
    rw [add_sub_cancel_left, ivDot_smul_left, norm_smul, Real.norm_of_nonneg htpos.le] at hmem
    have hpure : NonemptyInterval.pure (p.2.1 * (t * ‖z‖)) =
        t • NonemptyInterval.pure (p.2.1 * ‖z‖) := by
      rw [NonemptyInterval.smul_pure]
      congr 1
      ring
    rw [hpure, ← NonemptyInterval.smul_markovSub] at hmem
    have hsmul := compLe_smul_of_nonneg (inv_nonneg.mpr htpos.le) hmem
    rwa [← NonemptyInterval.mul_smul_real, inv_mul_cancel₀ htpos.ne', one_smul] at hsmul
  exact (isClosed_compLe_right L).mem_of_tendsto hlim hev_le

/-! ### Fréchet differentiability and gH-weak subdifferential -/

/-- Counterexample showing that `gH`-Fréchet differentiability does not imply global `gH`-weak
subdifferentiability even for `c ≥ 0`: `Φ y = [-(y 0)^2, -(y 0)^2]` is `gH`-Fréchet
differentiable at `0` with derivative `0`, yet `(0, c) ∉ ghWeakSubdiff Φ univ 0` for every
`c ≥ 0`. -/
theorem not_mem_ghWeakSubdiff_of_hasGHFrechetDerivAt :
    ∃ Φ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ,
      HasGHFrechetDerivAt Φ 0 univ 0 ∧
      ∀ c : {c : ℝ // 0 ≤ c}, (0, c) ∉ ghWeakSubdiff Φ univ 0 := by
  let Φ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun y ↦ NonemptyInterval.pure (-(y 0) ^ 2)
  refine ⟨Φ, hasGHFrechetDerivAt_pure_neg_sq, fun c hc ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (c.1 + 1)
  have hmem := (mem_ghWeakSubdiff Φ univ 0 (0, c)).mp hc y (mem_univ y)
  have hy0 : y 0 = c.1 + 1 := by simp [y]
  have hynorm : ‖y‖ = c.1 + 1 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith [c.2])]
  have h0 : Φ 0 = 0 := by simp [Φ]
  have hΦy : Φ y = NonemptyInterval.pure (-(c.1 + 1) ^ 2) := by simp [Φ, hy0]
  rw [sub_zero, ivDot_zero_right, hynorm, h0, NonemptyInterval.markovSub_zero,
    ← NonemptyInterval.pure_zero, NonemptyInterval.markovSub_pure, zero_sub, hΦy,
    NonemptyInterval.compLe_pure_iff] at hmem
  nlinarith [c.2]

/-- Local inclusion from `gH`-Fréchet differentiability to the `gH`-weak subdifferential: if `Φ`
is `gH`-Fréchet differentiable at `u` with derivative `G`, then for any `ε > 0` there exists
`δ > 0` such that `(G, ε)` is a `gH`-weak subgradient of `Φ` on `Y ∩ Metric.ball u δ` at `u`. -/
theorem mem_ghWeakSubdiff_ball_of_hasGHFrechetDerivAt {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (h : HasGHFrechetDerivAt Φ G Y u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, (G, ⟨ε, hε.le⟩) ∈ ghWeakSubdiff Φ (Y ∩ Metric.ball u δ) u := by
  have hlim := ((hasGHFrechetDerivAt_def Φ G Y u).mp h).2.2
  have hev := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hlim ε hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, ?_⟩
  rw [mem_ghWeakSubdiff]
  intro y hy
  by_cases hyu : y = u
  · subst hyu
    simp
  · have hxne : y - u ≠ 0 := sub_ne_zero.mpr hyu
    have hxdist : dist (y - u) 0 < δ := by
      simpa [dist_zero_right, dist_eq_norm] using Metric.mem_ball.mp hy.2
    have hlt := hball hxdist hxne
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (NonemptyInterval.norm_nonneg _)),
      add_sub_cancel] at hlt
    have hnorm_pos : 0 < ‖y - u‖ := norm_pos_iff.mpr hxne
    have hmul : ‖NonemptyInterval.markovSub (NonemptyInterval.markovSub (Φ y) (Φ u))
        (ivDot (y - u) G)‖ ≤ ε * ‖y - u‖ := by
      have h1 := mul_lt_mul_of_pos_left hlt hnorm_pos
      rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul] at h1
      linarith [h1]
    rw [NonemptyInterval.norm_markovSub, NonemptyInterval.dist_eq, max_le_iff] at hmul
    have hfst_abs := abs_le.mp hmul.1
    have hsnd_abs := abs_le.mp hmul.2
    rw [NonemptyInterval.compLe_def, fst_markovSub_pure, snd_markovSub_pure]
    exact ⟨by linarith [hfst_abs.1], by linarith [hsnd_abs.1]⟩

/-- Global membership in the `gH`-weak subdifferential under a lower supporting inequality:
whenever `G^T ⊙ (y - u) ≤ᵢ Φ y ⊖_{gH} Φ u` for all `y ∈ Y`, `(G, c)` is a global `gH`-weak
subgradient of `Φ` on `Y` at `u` for every `c ≥ 0`. -/
theorem mem_ghWeakSubdiff_of_hasGHFrechetDerivAt_of_support {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)}
    (hsup : ∀ y ∈ Y,
      NonemptyInterval.compLe (ivDot (y - u) G) (NonemptyInterval.markovSub (Φ y) (Φ u)))
    (c : {c : ℝ // 0 ≤ c}) :
    (G, c) ∈ ghWeakSubdiff Φ Y u := by
  rw [mem_ghWeakSubdiff]
  intro y hy
  have hc : 0 ≤ c.1 * ‖y - u‖ := mul_nonneg c.2 (norm_nonneg _)
  have hle : NonemptyInterval.compLe
      (NonemptyInterval.markovSub (ivDot (y - u) G) (NonemptyInterval.pure (c.1 * ‖y - u‖)))
      (ivDot (y - u) G) := by
    rw [NonemptyInterval.compLe_def, fst_markovSub_pure, snd_markovSub_pure]
    exact ⟨by linarith, by linarith⟩
  exact NonemptyInterval.compLe_trans hle (hsup y hy)

/-! ### Sum rule inclusion (Theorem 6) -/

/-- Counterexample showing the sum rule inclusion fails for `ℝ`-valued `gH`-Fréchet differentiable
summands without global lower support: `Φ₁ y = [(y 0)^2, (y 0)^2]` and
`Φ₂ y = [-(y 0)^2, -(y 0)^2]` are `gH`-Fréchet differentiable at `0`, yet `∂^w Φ₂(0) = ∅` while
`(0, 0) ∈ ∂^w (Φ₁ + Φ₂)(0)`. -/
theorem not_ghWeakSubdiff_sum_subset_quadratic :
    ∃ Φ₁ Φ₂ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ,
      HasGHFrechetDerivAt Φ₁ 0 univ 0 ∧
      HasGHFrechetDerivAt Φ₂ 0 univ 0 ∧
      (ghWeakSubdiff Φ₁ univ 0).Nonempty ∧
      ¬ (ghWeakSubdiff (fun y ↦ Φ₁ y + Φ₂ y) univ 0 ⊆
        weakSubgradSetAdd (ghWeakSubdiff Φ₁ univ 0) (ghWeakSubdiff Φ₂ univ 0)) := by
  let Φ₁ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun y ↦ NonemptyInterval.pure ((y 0) ^ 2)
  let Φ₂ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun y ↦ NonemptyInterval.pure (-(y 0) ^ 2)
  have h1 : HasGHFrechetDerivAt Φ₁ 0 univ 0 := hasGHFrechetDerivAt_pure_sq
  have h2 : HasGHFrechetDerivAt Φ₂ 0 univ 0 := hasGHFrechetDerivAt_pure_neg_sq
  have hne1 : ((0 : Fin 1 → NonemptyInterval ℝ), ⟨0, le_rfl⟩) ∈ ghWeakSubdiff Φ₁ univ 0 := by
    rw [mem_ghWeakSubdiff]
    intro y _
    simp [Φ₁, NonemptyInterval.compLe_def, sq_nonneg]
  have hsum : ∀ z, Φ₁ z + Φ₂ z = 0 := fun z ↦ by
    simp [Φ₁, Φ₂, NonemptyInterval.pure_add_pure]
  have hmem_sum : ((0 : Fin 1 → NonemptyInterval ℝ), ⟨0, le_rfl⟩) ∈
      ghWeakSubdiff (fun y ↦ Φ₁ y + Φ₂ y) univ 0 := by
    rw [mem_ghWeakSubdiff]
    intro y _
    simp [hsum]
  refine ⟨Φ₁, Φ₂, h1, h2, ⟨_, hne1⟩, fun hsub ↦ ?_⟩
  rcases (mem_weakSubgradSetAdd).mp (hsub hmem_sum) with ⟨p₁, _, p₂, hp₂, _⟩
  let t : ℝ := max 1 (p₂.2.1 - (p₂.1 0).snd + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) t
  have hy0 : y 0 = t := by simp [y]
  have hynorm : ‖y‖ = t := by rw [PiLp.norm_single, Real.norm_of_nonneg ht_pos.le]
  have hmem := (mem_ghWeakSubdiff Φ₂ univ 0 p₂).mp hp₂ y (mem_univ y)
  have h0 : Φ₂ 0 = 0 := by simp [Φ₂]
  have hΦ₂y : Φ₂ y = NonemptyInterval.pure (-t ^ 2) := by simp [Φ₂, hy0]
  rw [sub_zero, ivDot_finOne, hy0, hynorm, h0, NonemptyInterval.markovSub_zero, hΦ₂y,
    NonemptyInterval.compLe_def, snd_markovSub_pure, NonemptyInterval.smul_of_nonneg ht_pos.le]
    at hmem
  have hsnd : t * (p₂.1 0).snd - p₂.2.1 * t ≤ -t ^ 2 := hmem.2
  have hge1 : 1 ≤ t + (p₂.1 0).snd - p₂.2.1 := by
    have : p₂.2.1 - (p₂.1 0).snd + 1 ≤ t := le_max_right _ _
    linarith
  nlinarith [mul_pos ht_pos (lt_of_lt_of_le zero_lt_one hge1)]

/-- Counterexample showing that even when `Φ₂` is `gH`-Fréchet differentiable with exact global
affine `gH`-difference `Φ₂ y ⊖_{gH} Φ₂ 0 = G₂^T ⊙ y` and `w(G₂) ≤ w(G)`, the width-mismatch in
`gH`-difference of sums prevents `∂^w(Φ₁ + Φ₂)(0) ⊆ ∂^w Φ₁(0) + ∂^w Φ₂(0)`. -/
theorem not_ghWeakSubdiff_sum_subset_width :
    ∃ (Y : Set (EuclideanSpace ℝ (Fin 1)))
      (Φ₁ Φ₂ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ)
      (G₂ G : Fin 1 → NonemptyInterval ℝ),
      0 ∈ Y ∧
      (ghWeakSubdiff Φ₁ Y 0).Nonempty ∧
      HasGHFrechetDerivAt Φ₂ G₂ Y 0 ∧
      (∀ y ∈ Y, NonemptyInterval.markovSub (Φ₂ y) (Φ₂ 0) = ivDot (y - 0) G₂) ∧
      (∀ i, (G₂ i).length ≤ (G i).length) ∧
      (G, ⟨0, le_rfl⟩) ∈ ghWeakSubdiff (fun y ↦ Φ₁ y + Φ₂ y) Y 0 ∧
      (G, ⟨0, le_rfl⟩) ∉ weakSubgradSetAdd (ghWeakSubdiff Φ₁ Y 0) (ghWeakSubdiff Φ₂ Y 0) := by
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let Φ₁ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun y ↦ ⟨(0, 10 * |y 0|), by positivity⟩
  let Φ₂ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun y ↦ NonemptyInterval.unordered (5 * y 0) 5
  let G₂ : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(0, 5), by norm_num⟩
  let G : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(4, 10), by norm_num⟩
  have hY0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Y := Metric.mem_ball_self zero_lt_one
  have hlt_lem : ∀ y ∈ Y, 5 * y 0 ≤ 5 := by
    intro y hy
    have hnorm : ‖y‖ < 1 := by simpa [Y, Metric.mem_ball, dist_zero_right] using hy
    have hyabs : |y 0| < 1 := lt_of_le_of_lt (abs_apply_le_norm y 0) hnorm
    linarith [(abs_lt.mp hyabs).2]
  have hΦ₂_eq : ∀ y (hy : y ∈ Y), Φ₂ y = ⟨(5 * y 0, 5), hlt_lem y hy⟩ :=
    fun y hy ↦ NonemptyInterval.unordered_of_le (hlt_lem y hy)
  have hΦ₂0 : Φ₂ 0 = ⟨(0, 5), by norm_num⟩ := by
    simpa using hΦ₂_eq 0 hY0
  have haff : ∀ y ∈ Y, NonemptyInterval.markovSub (Φ₂ y) (Φ₂ 0) = ivDot (y - 0) G₂ := by
    intro y hy
    rw [hΦ₂_eq y hy, hΦ₂0, sub_zero, ivDot_finOne, NonemptyInterval.markovSub_def,
      NonemptyInterval.smul_def, NonemptyInterval.unordered_comm (y 0 * (G₂ 0).fst)]
    change NonemptyInterval.unordered (5 * y 0 - 0) (5 - 5) =
      NonemptyInterval.unordered (y 0 * 5) (y 0 * 0)
    simp [mul_comm]
  have hderiv₂ : HasGHFrechetDerivAt Φ₂ G₂ Y 0 := by
    rw [hasGHFrechetDerivAt_def]
    refine ⟨hY0, Metric.isOpen_ball, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1))
      zero_lt_one)] with h hh
    have hhY : 0 + h ∈ Y := by simpa [Y] using hh
    have heq := haff (0 + h) hhY
    rw [add_sub_cancel_left] at heq
    rw [heq, NonemptyInterval.markovSub_self, NonemptyInterval.norm_zero, mul_zero]
  have hne1 : ((0 : Fin 1 → NonemptyInterval ℝ), ⟨0, le_rfl⟩) ∈ ghWeakSubdiff Φ₁ Y 0 := by
    rw [mem_ghWeakSubdiff]
    intro y _
    have hΦ₁0 : Φ₁ 0 = 0 := by ext <;> simp [Φ₁]
    rw [hΦ₁0, NonemptyInterval.markovSub_zero, ivDot_zero_right, zero_mul,
      NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero, NonemptyInterval.compLe_def]
    exact ⟨le_rfl, by simp only [Φ₁]; positivity⟩
  have hlen : ∀ i : Fin 1, (G₂ i).length ≤ (G i).length := by
    intro i
    fin_cases i
    simp [NonemptyInterval.length, G₂, G]
    norm_num
  have hmem_sum : (G, ⟨0, le_rfl⟩) ∈ ghWeakSubdiff (fun y ↦ Φ₁ y + Φ₂ y) Y 0 := by
    rw [mem_ghWeakSubdiff]
    intro y hy
    have hΦ₁0 : Φ₁ 0 = 0 := by ext <;> simp [Φ₁]
    have hdiff_fst : (Φ₁ y + Φ₂ y).fst - (Φ₁ 0 + Φ₂ 0).fst = 5 * y 0 := by
      change (Φ₁ y).fst + (Φ₂ y).fst - ((Φ₁ 0).fst + (Φ₂ 0).fst) = 5 * y 0
      rw [hΦ₂_eq y hy, hΦ₂0, hΦ₁0]
      simp [Φ₁]
    have hdiff_snd : (Φ₁ y + Φ₂ y).snd - (Φ₁ 0 + Φ₂ 0).snd = 10 * |y 0| := by
      change (Φ₁ y).snd + (Φ₂ y).snd - ((Φ₁ 0).snd + (Φ₂ 0).snd) = 10 * |y 0|
      rw [hΦ₂_eq y hy, hΦ₂0, hΦ₁0]
      simp [Φ₁]
    have hle_diff : 5 * y 0 ≤ 10 * |y 0| := by linarith [le_abs_self (y 0), abs_nonneg (y 0)]
    have hmarkov : NonemptyInterval.markovSub (Φ₁ y + Φ₂ y) (Φ₁ 0 + Φ₂ 0) =
        ⟨(5 * y 0, 10 * |y 0|), hle_diff⟩ := by
      rw [NonemptyInterval.markovSub_def, hdiff_fst, hdiff_snd,
        NonemptyInterval.unordered_of_le hle_diff]
    rw [sub_zero, ivDot_finOne, zero_mul, NonemptyInterval.pure_zero,
      NonemptyInterval.markovSub_zero, hmarkov, NonemptyInterval.compLe_def]
    rcases le_total 0 (y 0) with hy0 | hy0
    · rw [NonemptyInterval.smul_of_nonneg hy0]
      change y 0 * 4 ≤ 5 * y 0 ∧ y 0 * 10 ≤ 10 * |y 0|
      rw [abs_of_nonneg hy0]
      constructor <;> linarith
    · rw [NonemptyInterval.smul_of_nonpos hy0]
      change y 0 * 10 ≤ 5 * y 0 ∧ y 0 * 4 ≤ 10 * |y 0|
      rw [abs_of_nonpos hy0]
      constructor <;> linarith
  refine ⟨Y, Φ₁, Φ₂, G₂, G, hY0, ⟨_, hne1⟩, hderiv₂, haff, hlen, hmem_sum, ?_⟩
  intro hadd
  rcases mem_weakSubgradSetAdd.mp hadd with ⟨p₁, hp₁, p₂, hp₂, hpeq⟩
  have hc_sum : (0 : ℝ) = p₁.2.1 + p₂.2.1 := by
    simpa [weakSubgradPairAdd_snd_val] using
      congrArg (fun p : (Fin 1 → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} ↦ p.2.1) hpeq
  have hc1 : p₁.2.1 = 0 := by linarith [p₁.2.2, p₂.2.2]
  have hc2 : p₂.2.1 = 0 := by linarith [p₁.2.2, p₂.2.2]
  let y₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
  have hy₀_mem : y₀ ∈ Y := by
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hy₀_0 : y₀ 0 = 1 / 2 := by simp [y₀]
  have h1 := (mem_ghWeakSubdiff Φ₁ Y 0 p₁).mp hp₁ y₀ hy₀_mem
  have h2 := (mem_ghWeakSubdiff Φ₂ Y 0 p₂).mp hp₂ y₀ hy₀_mem
  have hΦ₁0 : Φ₁ 0 = 0 := by ext <;> simp [Φ₁]
  rw [sub_zero, ivDot_finOne, hy₀_0, hc1, zero_mul, NonemptyInterval.pure_zero,
    NonemptyInterval.markovSub_zero, hΦ₁0, NonemptyInterval.markovSub_zero,
    NonemptyInterval.smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    NonemptyInterval.compLe_def] at h1
  have hp1_fst : (p₁.1 0).fst ≤ 0 := by
    have : 1 / 2 * (p₁.1 0).fst ≤ 0 := by simpa [Φ₁] using h1.1
    linarith
  rw [sub_zero, haff y₀ hy₀_mem, sub_zero, ivDot_finOne, ivDot_finOne, hy₀_0, hc2, zero_mul,
    NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero,
    NonemptyInterval.smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    NonemptyInterval.smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    NonemptyInterval.compLe_def] at h2
  have hp2_fst : (p₂.1 0).fst ≤ 0 := by
    have : 1 / 2 * (p₂.1 0).fst ≤ 1 / 2 * (G₂ 0).fst := h2.1
    change 1 / 2 * (p₂.1 0).fst ≤ 1 / 2 * 0 at this
    linarith
  have hG0 : (G 0).fst = (p₁.1 0).fst + (p₂.1 0).fst := by
    have hg := congrArg (fun p : (Fin 1 → NonemptyInterval ℝ) × {c : ℝ // 0 ≤ c} ↦ (p.1 0).fst)
      hpeq
    simpa [weakSubgradPairAdd_fst, ivVecAdd_apply] using hg
  change (4 : ℝ) = (p₁.1 0).fst + (p₂.1 0).fst at hG0
  linarith

/-- One-sided sum rule inclusion for pure real-valued `Φ₂`: when
`Φ₂ y = NonemptyInterval.pure (f₂ y)` satisfies the global affine identity
`f₂ y - f₂ u = ∑ i, (y i - u i) * g₂ i` on `Y`,
`∂^w (Φ₁ + Φ₂)(u) ⊆ ∂^w Φ₁(u) + ∂^w Φ₂(u)`. -/
theorem ghWeakSubdiff_sum_subset_pure {n : ℕ}
    {Φ₁ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {g₂ : Fin n → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)}
    (haff : ∀ y ∈ Y, f₂ y - f₂ u = ∑ i : Fin n, (y i - u i) * g₂ i) :
    ghWeakSubdiff (fun y ↦ Φ₁ y + NonemptyInterval.pure (f₂ y)) Y u ⊆
      weakSubgradSetAdd (ghWeakSubdiff Φ₁ Y u)
        (ghWeakSubdiff (fun y ↦ NonemptyInterval.pure (f₂ y)) Y u) := by
  intro p hp
  let G₂ : Fin n → NonemptyInterval ℝ := fun i ↦ NonemptyInterval.pure (g₂ i)
  let H₁ : Fin n → NonemptyInterval ℝ := fun i ↦ NonemptyInterval.markovSub (p.1 i) (G₂ i)
  have hlen : ∀ i : Fin n, (G₂ i).length ≤ (p.1 i).length := fun i ↦ by
    have h0 : (G₂ i).length = 0 := by simp [G₂, NonemptyInterval.length]
    rw [h0]
    exact NonemptyInterval.length_nonneg (p.1 i)
  have hp2 : (G₂, ⟨0, le_rfl⟩) ∈ ghWeakSubdiff (fun y ↦ NonemptyInterval.pure (f₂ y)) Y u := by
    rw [mem_ghWeakSubdiff]
    intro y hy
    have hdot : ivDot (y - u) G₂ = NonemptyInterval.pure (f₂ y - f₂ u) := by
      rw [ivDot_pure_fun, haff y hy]
      simp [PiLp.sub_apply]
    rw [hdot, zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero,
      NonemptyInterval.markovSub_pure]
    exact NonemptyInterval.compLe_refl _
  have hp1 : (H₁, p.2) ∈ ghWeakSubdiff Φ₁ Y u := by
    rw [mem_ghWeakSubdiff]
    intro y hy
    have hdot : ivDot (y - u) H₁ =
        NonemptyInterval.markovSub (ivDot (y - u) p.1) (NonemptyInterval.pure (f₂ y - f₂ u)) := by
      have hdot2 : ivDot (y - u) G₂ = NonemptyInterval.pure (f₂ y - f₂ u) := by
        rw [ivDot_pure_fun, haff y hy]
        simp [PiLp.sub_apply]
      rw [← hdot2, ← markovSub_ivDot_of_length_le (y - u) hlen]
    rw [hdot, ← markovSub_pure_comm]
    have hsum_sub : NonemptyInterval.markovSub (Φ₁ y + NonemptyInterval.pure (f₂ y))
        (Φ₁ u + NonemptyInterval.pure (f₂ u)) =
        NonemptyInterval.markovSub (Φ₁ y) (Φ₁ u) + NonemptyInterval.pure (f₂ y - f₂ u) := by
      ext
      · simp only [NonemptyInterval.fst_markovSub, NonemptyInterval.toProd_add, Prod.fst_add,
          Prod.snd_add, NonemptyInterval.pure_fst, NonemptyInterval.pure_snd]
        rcases le_total ((Φ₁ y).fst - (Φ₁ u).fst) ((Φ₁ y).snd - (Φ₁ u).snd) with h | h
        · have h' : (Φ₁ y).fst + f₂ y - ((Φ₁ u).fst + f₂ u) ≤
              (Φ₁ y).snd + f₂ y - ((Φ₁ u).snd + f₂ u) := by linarith
          rw [min_eq_left h', min_eq_left h]
          ring
        · have h' : (Φ₁ y).snd + f₂ y - ((Φ₁ u).snd + f₂ u) ≤
              (Φ₁ y).fst + f₂ y - ((Φ₁ u).fst + f₂ u) := by linarith
          rw [min_eq_right h', min_eq_right h]
          ring
      · simp only [NonemptyInterval.snd_markovSub, NonemptyInterval.toProd_add, Prod.fst_add,
          Prod.snd_add, NonemptyInterval.pure_fst, NonemptyInterval.pure_snd]
        rcases le_total ((Φ₁ y).fst - (Φ₁ u).fst) ((Φ₁ y).snd - (Φ₁ u).snd) with h | h
        · have h' : (Φ₁ y).fst + f₂ y - ((Φ₁ u).fst + f₂ u) ≤
              (Φ₁ y).snd + f₂ y - ((Φ₁ u).snd + f₂ u) := by linarith
          rw [max_eq_right h', max_eq_right h]
          ring
        · have h' : (Φ₁ y).snd + f₂ y - ((Φ₁ u).snd + f₂ u) ≤
              (Φ₁ y).fst + f₂ y - ((Φ₁ u).fst + f₂ u) := by linarith
          rw [max_eq_left h', max_eq_left h]
          ring
    have hmem := (mem_ghWeakSubdiff _ Y u p).mp hp y hy
    rw [hsum_sub] at hmem
    exact markovSub_compLe_of_compLe_add hmem
  refine mem_weakSubgradSetAdd.mpr ⟨(H₁, p.2), hp1, (G₂, ⟨0, le_rfl⟩), hp2, ?_⟩
  refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext ?_)
  · rw [weakSubgradPairAdd_fst, ivVecAdd_apply]
    exact (markovSub_add_cancel_of_length_le (hlen i)).symm
  · simp [weakSubgradPairAdd_snd_val]

/-- One-sided sum rule inclusion for general interval-valued `Φ₂` under matching width-difference
orientation: if `Φ₂ y ⊖_{gH} Φ₂ u = G₂^T ⊙ (y - u)`, `w(G₂ i) ≤ w(G i)` for all `i`, and
`Φ₁, Φ₂` have matching width-difference orientation on `Y`, then `(G, c) ∈ ∂^w (Φ₁ + Φ₂)(u)`
decomposes into `∂^w Φ₁(u) + ∂^w Φ₂(u)`. -/
theorem ghWeakSubdiff_sum_subset_same_width_dir {n : ℕ}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G G₂ : Fin n → NonemptyInterval ℝ} {c : {c : ℝ // 0 ≤ c}}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)}
    (haff : ∀ y ∈ Y, NonemptyInterval.markovSub (Φ₂ y) (Φ₂ u) = ivDot (y - u) G₂)
    (hmem : (G, c) ∈ ghWeakSubdiff (fun y ↦ Φ₁ y + Φ₂ y) Y u)
    (hlen : ∀ i, (G₂ i).length ≤ (G i).length)
    (horient : ∀ y ∈ Y,
      ((Φ₁ y).fst - (Φ₁ u).fst ≤ (Φ₁ y).snd - (Φ₁ u).snd ∧
        (Φ₂ y).fst - (Φ₂ u).fst ≤ (Φ₂ y).snd - (Φ₂ u).snd) ∨
      ((Φ₁ y).snd - (Φ₁ u).snd ≤ (Φ₁ y).fst - (Φ₁ u).fst ∧
        (Φ₂ y).snd - (Φ₂ u).snd ≤ (Φ₂ y).fst - (Φ₂ u).fst)) :
    (G, c) ∈ weakSubgradSetAdd (ghWeakSubdiff Φ₁ Y u) (ghWeakSubdiff Φ₂ Y u) := by
  let H₁ : Fin n → NonemptyInterval ℝ := fun i ↦ NonemptyInterval.markovSub (G i) (G₂ i)
  have hp2 : (G₂, ⟨0, le_rfl⟩) ∈ ghWeakSubdiff Φ₂ Y u := by
    rw [mem_ghWeakSubdiff]
    intro y hy
    rw [haff y hy, zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero]
    exact NonemptyInterval.compLe_refl _
  have hp1 : (H₁, c) ∈ ghWeakSubdiff Φ₁ Y u := by
    rw [mem_ghWeakSubdiff]
    intro y hy
    have hdot : ivDot (y - u) H₁ =
        NonemptyInterval.markovSub (ivDot (y - u) G) (NonemptyInterval.markovSub (Φ₂ y) (Φ₂ u)) :=
      by rw [haff y hy, ← markovSub_ivDot_of_length_le (y - u) hlen]
    rw [hdot, ← markovSub_pure_comm]
    have hsum_sub : NonemptyInterval.markovSub (Φ₁ y + Φ₂ y) (Φ₁ u + Φ₂ u) =
        NonemptyInterval.markovSub (Φ₁ y) (Φ₁ u) + NonemptyInterval.markovSub (Φ₂ y) (Φ₂ u) := by
      rcases horient y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hsum : (Φ₁ y).fst + (Φ₂ y).fst - ((Φ₁ u).fst + (Φ₂ u).fst) ≤
            (Φ₁ y).snd + (Φ₂ y).snd - ((Φ₁ u).snd + (Φ₂ u).snd) := by linarith
        ext
        · change min ((Φ₁ y).fst + (Φ₂ y).fst - ((Φ₁ u).fst + (Φ₂ u).fst))
              ((Φ₁ y).snd + (Φ₂ y).snd - ((Φ₁ u).snd + (Φ₂ u).snd)) =
            min ((Φ₁ y).fst - (Φ₁ u).fst) ((Φ₁ y).snd - (Φ₁ u).snd) +
              min ((Φ₂ y).fst - (Φ₂ u).fst) ((Φ₂ y).snd - (Φ₂ u).snd)
          rw [min_eq_left hsum, min_eq_left h1, min_eq_left h2]
          ring
        · change max ((Φ₁ y).fst + (Φ₂ y).fst - ((Φ₁ u).fst + (Φ₂ u).fst))
              ((Φ₁ y).snd + (Φ₂ y).snd - ((Φ₁ u).snd + (Φ₂ u).snd)) =
            max ((Φ₁ y).fst - (Φ₁ u).fst) ((Φ₁ y).snd - (Φ₁ u).snd) +
              max ((Φ₂ y).fst - (Φ₂ u).fst) ((Φ₂ y).snd - (Φ₂ u).snd)
          rw [max_eq_right hsum, max_eq_right h1, max_eq_right h2]
          ring
      · have hsum : (Φ₁ y).snd + (Φ₂ y).snd - ((Φ₁ u).snd + (Φ₂ u).snd) ≤
            (Φ₁ y).fst + (Φ₂ y).fst - ((Φ₁ u).fst + (Φ₂ u).fst) := by linarith
        ext
        · change min ((Φ₁ y).fst + (Φ₂ y).fst - ((Φ₁ u).fst + (Φ₂ u).fst))
              ((Φ₁ y).snd + (Φ₂ y).snd - ((Φ₁ u).snd + (Φ₂ u).snd)) =
            min ((Φ₁ y).fst - (Φ₁ u).fst) ((Φ₁ y).snd - (Φ₁ u).snd) +
              min ((Φ₂ y).fst - (Φ₂ u).fst) ((Φ₂ y).snd - (Φ₂ u).snd)
          rw [min_eq_right hsum, min_eq_right h1, min_eq_right h2]
          ring
        · change max ((Φ₁ y).fst + (Φ₂ y).fst - ((Φ₁ u).fst + (Φ₂ u).fst))
              ((Φ₁ y).snd + (Φ₂ y).snd - ((Φ₁ u).snd + (Φ₂ u).snd)) =
            max ((Φ₁ y).fst - (Φ₁ u).fst) ((Φ₁ y).snd - (Φ₁ u).snd) +
              max ((Φ₂ y).fst - (Φ₂ u).fst) ((Φ₂ y).snd - (Φ₂ u).snd)
          rw [max_eq_left hsum, max_eq_left h1, max_eq_left h2]
          ring
    have hsub := (mem_ghWeakSubdiff _ Y u (G, c)).mp hmem y hy
    rw [hsum_sub] at hsub
    exact markovSub_compLe_of_compLe_add hsub
  refine mem_weakSubgradSetAdd.mpr ⟨(H₁, c), hp1, (G₂, ⟨0, le_rfl⟩), hp2, ?_⟩
  refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext ?_)
  · rw [weakSubgradPairAdd_fst, ivVecAdd_apply]
    exact (markovSub_add_cancel_of_length_le (hlen i)).symm
  · simp [weakSubgradPairAdd_snd_val]

/-! ### Necessary optimality condition for weak efficient point of `Φ₁ + Φ₂` -/

/-- Counterexample showing that `gH`-Fréchet differentiability of `Φ₁` and weak efficiency of
`Φ₁ + Φ₂` at `u` do not imply `(-1 • Φ₁'(u), 0) ∈ ∂^w Φ₂(u)` globally: take
`Φ₁ y = [(y 0)^2, (y 0)^2]` and `Φ₂ y = [-1/2 * (y 0)^2, -1/2 * (y 0)^2]` on `univ` at `0`. -/
theorem not_neg_frechet_mem_ghWeakSubdiff_sum :
    ∃ Φ₁ Φ₂ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ,
      HasGHFrechetDerivAt Φ₁ 0 univ 0 ∧
      IsWeakEfficientPoint (fun y ↦ Φ₁ y + Φ₂ y) univ 0 ∧
      (fun i ↦ (-1 : ℝ) • (0 : Fin 1 → NonemptyInterval ℝ) i, ⟨0, le_rfl⟩) ∉
        ghWeakSubdiff Φ₂ univ 0 := by
  let Φ₁ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun y ↦ NonemptyInterval.pure ((y 0) ^ 2)
  let Φ₂ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun y ↦ NonemptyInterval.pure (-(1 / 2 : ℝ) * (y 0) ^ 2)
  have h1 : HasGHFrechetDerivAt Φ₁ 0 univ 0 := hasGHFrechetDerivAt_pure_sq
  have heff : IsWeakEfficientPoint (fun y ↦ Φ₁ y + Φ₂ y) univ 0 := by
    rw [isWeakEfficientPoint_def]
    refine ⟨mem_univ 0, fun y _ ↦ ?_⟩
    have h0_sum : Φ₁ 0 + Φ₂ 0 = 0 := by simp [Φ₁, Φ₂]
    have hy_sum : Φ₁ y + Φ₂ y = NonemptyInterval.pure ((1 / 2 : ℝ) * (y 0) ^ 2) := by
      simp only [Φ₁, Φ₂, NonemptyInterval.pure_add_pure]
      congr 1
      ring
    rw [h0_sum, hy_sum, ← NonemptyInterval.pure_zero, NonemptyInterval.compLe_pure_iff]
    positivity
  refine ⟨Φ₁, Φ₂, h1, heff, fun hmem ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have h0 := (mem_ghWeakSubdiff Φ₂ univ 0 _).mp hmem y (mem_univ y)
  have hy0 : y 0 = 1 := by simp [y]
  have hΦ₂0 : Φ₂ 0 = 0 := by simp [Φ₂]
  have hΦ₂y : Φ₂ y = NonemptyInterval.pure (-(1 / 2 : ℝ)) := by simp [Φ₂, hy0]
  have hdot0 : ivDot (y - 0) (fun i ↦ (-1 : ℝ) • (0 : Fin 1 → NonemptyInterval ℝ) i) = 0 := by
    rw [ivDot_smul_right, ivDot_zero_right, NonemptyInterval.smul_zero]
  rw [hdot0, zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero,
    hΦ₂0, NonemptyInterval.markovSub_zero, hΦ₂y, ← NonemptyInterval.pure_zero,
    NonemptyInterval.compLe_pure_iff] at h0
  norm_num at h0

/-- Local necessary optimality condition for a weak efficient point of `Φ₁ + Φ₂`: if `Φ₁` is
`gH`-Fréchet differentiable at `u` with derivative `G` and `u` is a weak efficient point of
`Φ₁ + Φ₂`, then for every `ε > 0` there exists `δ > 0` with `(-1 • G, ε) ∈ ∂^w Φ₂(u)` on
`Y ∩ Metric.ball u δ`. -/
theorem neg_frechet_mem_ghWeakSubdiff_sum_ball {n : ℕ}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)}
    (hderiv : HasGHFrechetDerivAt Φ₁ G Y u)
    (heff : IsWeakEfficientPoint (fun y ↦ Φ₁ y + Φ₂ y) Y u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, (fun i ↦ (-1 : ℝ) • G i, ⟨ε, hε.le⟩) ∈
      ghWeakSubdiff Φ₂ (Y ∩ Metric.ball u δ) u := by
  obtain ⟨δ, hδ, hmem⟩ :=
    mem_ghWeakSubdiff_ball_of_hasGHFrechetDerivAt (hasGHFrechetDerivAt_neg hderiv) hε
  refine ⟨δ, hδ, ?_⟩
  rw [mem_ghWeakSubdiff]
  intro y hy
  have h1 := (mem_ghWeakSubdiff _ (Y ∩ Metric.ball u δ) u _).mp hmem y hy
  have h2 := compLe_markovSub_neg_of_compLe_add ((isWeakEfficientPoint_def _ _ _).mp heff |>.2 y
    hy.1)
  exact NonemptyInterval.compLe_trans h1 h2

/-- Global necessary optimality condition for `Φ₁ + Φ₂` under an upper supporting inequality: if
`u` is a weak efficient point of `Φ₁ + Φ₂` on `Y` and `Φ₁ y ⊖_{gH} Φ₁ u ≤ᵢ G^T ⊙ (y - u)` for
all `y ∈ Y`, then `(-1 • G, 0) ∈ ∂^w Φ₂(u)`. -/
theorem neg_frechet_mem_ghWeakSubdiff_sum_of_upper_support {n : ℕ}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)}
    (heff : IsWeakEfficientPoint (fun y ↦ Φ₁ y + Φ₂ y) Y u)
    (hupper : ∀ y ∈ Y,
      NonemptyInterval.compLe (NonemptyInterval.markovSub (Φ₁ y) (Φ₁ u)) (ivDot (y - u) G)) :
    (fun i ↦ (-1 : ℝ) • G i, ⟨0, le_rfl⟩) ∈ ghWeakSubdiff Φ₂ Y u := by
  rw [mem_ghWeakSubdiff]
  intro y hy
  have hneg := compLe_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) (hupper y hy)
  rw [← ivDot_smul_right, ← neg_one_smul_markovSub] at hneg
  have h2 := compLe_markovSub_neg_of_compLe_add ((isWeakEfficientPoint_def _ _ _).mp heff |>.2 y hy)
  rw [zero_mul, NonemptyInterval.pure_zero, NonemptyInterval.markovSub_zero]
  exact NonemptyInterval.compLe_trans hneg h2

/-! ### Stationary optimality condition for `gH`-Fréchet differentiable IVF -/

/-- Stationary optimality condition at a weak efficient point: if `Ψ` is `gH`-Fréchet
differentiable at `u` with derivative `G` and `u` is a weak efficient point of `Ψ` on `Y`, then
`G = 0`. -/
theorem eq_zero_of_hasGHFrechetDerivAt_of_isWeakEfficientPoint {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)}
    (hderiv : HasGHFrechetDerivAt Ψ G Y u)
    (heff : IsWeakEfficientPoint Ψ Y u) :
    G = 0 := by
  have hdot : ∀ v : EuclideanSpace ℝ (Fin n), ivDot v G = 0 := by
    intro v
    have hpos := compLe_zero_ivDot_of_hasGHFrechetDerivAt_of_isWeakEfficientPoint hderiv heff v
    have hneg := compLe_zero_ivDot_of_hasGHFrechetDerivAt_of_isWeakEfficientPoint hderiv heff (-v)
    have hle0 : NonemptyInterval.compLe (ivDot v G) 0 := by
      rw [ivDot_neg_left, NonemptyInterval.compLe_def, NonemptyInterval.fst_neg,
        NonemptyInterval.snd_neg, NonemptyInterval.toProd_zero, Prod.fst_zero, Prod.snd_zero]
        at hneg
      rw [NonemptyInterval.compLe_def, NonemptyInterval.toProd_zero, Prod.fst_zero, Prod.snd_zero]
      exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩
    exact NonemptyInterval.compLe_antisymm hle0 hpos
  funext i
  rw [← ivDot_single_one i G, hdot, Pi.zero_apply]

/-- Directional stationary condition at a weak efficient point: if `Ψ` is `gH`-Fréchet
differentiable at `u` with derivative `G` and `u` is a weak efficient point of `Ψ` on `Y`, then
`G^T ⊙ (y - u) = 0` for all `y ∈ Y`. -/
theorem ivDot_eq_zero_of_isWeakEfficientPoint {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)}
    (hderiv : HasGHFrechetDerivAt Ψ G Y u)
    (heff : IsWeakEfficientPoint Ψ Y u) :
    ∀ y ∈ Y, ivDot (y - u) G = 0 := by
  rw [eq_zero_of_hasGHFrechetDerivAt_of_isWeakEfficientPoint hderiv heff]
  intro y _
  exact ivDot_zero_right (y - u)

/-- Counterexample showing vanishing of the `gH`-Fréchet derivative does not imply weak efficiency:
`Ψ y = [(y 0)^3, (y 0)^3]` has `gH`-Fréchet derivative `0` at `0` (so `0^T ⊙ (y - 0) = 0`), yet
`0` is not a weak efficient point of `Ψ` on `univ`. -/
theorem not_isWeakEfficientPoint_of_ivDot_eq_zero :
    ∃ Ψ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ,
      HasGHFrechetDerivAt Ψ 0 univ 0 ∧
      (∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))), ivDot (y - 0) 0 = 0) ∧
      ¬ IsWeakEfficientPoint Ψ univ 0 := by
  let Ψ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun y ↦ NonemptyInterval.pure ((y 0) ^ 3)
  have hderiv : HasGHFrechetDerivAt Ψ 0 univ 0 := by
    refine hasGHFrechetDerivAt_pure_zero_of_sq (C := 1) (by simp) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one] with h hh
    have hnorm : ‖h‖ ≤ 1 :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hh : ‖h‖ < 1).le
    have habs : |h 0| ≤ ‖h‖ := abs_apply_le_norm h 0
    rw [abs_pow, one_mul]
    calc |h 0| ^ 3 = |h 0| ^ 2 * |h 0| := by ring
      _ = (h 0) ^ 2 * |h 0| := by rw [sq_abs]
      _ ≤ ‖h‖ ^ 2 * 1 := mul_le_mul (sq_apply_le_norm_sq h 0)
          (habs.trans hnorm) (abs_nonneg _) (sq_nonneg _)
      _ = ‖h‖ ^ 2 := mul_one _
  refine ⟨Ψ, hderiv, fun y _ ↦ ivDot_zero_right _, fun heff ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (-1)
  have h0 := ((isWeakEfficientPoint_def _ _ _).mp heff).2 y (mem_univ y)
  have hy0 : y 0 = -1 := by simp [y]
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hΨy : Ψ y = NonemptyInterval.pure (-1) := by
    change NonemptyInterval.pure ((y 0) ^ 3) = NonemptyInterval.pure (-1)
    rw [hy0]
    congr 1
    norm_num
  rw [hΨ0, hΨy, ← NonemptyInterval.pure_zero, NonemptyInterval.compLe_pure_iff] at h0
  norm_num at h0

/-- Sufficient stationary condition for weak efficiency under a global lower supporting inequality:
if `u ∈ Y`, `G^T ⊙ (y - u) ≤ᵢ Ψ y ⊖_{gH} Ψ u`, and `G^T ⊙ (y - u) = 0` for all `y ∈ Y`, then
`u` is a weak efficient point of `Ψ` on `Y`. -/
theorem isWeakEfficientPoint_of_ivDot_eq_zero_of_support {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Y)
    (hsup : ∀ y ∈ Y,
      NonemptyInterval.compLe (ivDot (y - u) G) (NonemptyInterval.markovSub (Ψ y) (Ψ u)))
    (hzero : ∀ y ∈ Y, ivDot (y - u) G = 0) :
    IsWeakEfficientPoint Ψ Y u := by
  rw [isWeakEfficientPoint_def]
  refine ⟨hu, fun y hy ↦ (compLe_iff_zero_compLe_markovSub _ _).mpr ?_⟩
  simpa [hzero y hy] using hsup y hy

/-! ### Linearization comparison (Theorem 9) and supremum characterization (Theorem 10) -/

/-- Counterexample showing nonemptiness of the `gH`-weak subdifferential is not preserved between a
`gH`-Fréchet differentiable function and its linearization: `Ψ y = [-(y 0)^2, -(y 0)^2]` has
`gH`-Fréchet derivative `0` at `0` whose linearization has nonempty `gH`-weak subdifferential at
`0`, yet `∂^w Ψ(0) = ∅` on `univ`. -/
theorem not_ghWeakSubdiff_nonempty_iff_linearization :
    ∃ Ψ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ,
      HasGHFrechetDerivAt Ψ 0 univ 0 ∧
      (ghWeakSubdiff (fun z ↦ ivDot z (0 : Fin 1 → NonemptyInterval ℝ))
        ((fun z ↦ (0 : EuclideanSpace ℝ (Fin 1)) + z) ⁻¹' univ) 0).Nonempty ∧
      ¬ (ghWeakSubdiff Ψ univ 0).Nonempty := by
  let Ψ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun y ↦ NonemptyInterval.pure (-(y 0) ^ 2)
  have hmem_lin : ((0 : Fin 1 → NonemptyInterval ℝ), ⟨0, le_rfl⟩) ∈
      ghWeakSubdiff (fun z ↦ ivDot z (0 : Fin 1 → NonemptyInterval ℝ))
        ((fun z ↦ (0 : EuclideanSpace ℝ (Fin 1)) + z) ⁻¹' univ) 0 := by
    rw [mem_ghWeakSubdiff]
    intro z _
    simp
  refine ⟨Ψ, hasGHFrechetDerivAt_pure_neg_sq, ⟨_, hmem_lin⟩, ?_⟩
  rintro ⟨p, hp⟩
  let t : ℝ := ivVecNorm p.1 + p.2.1 + 1
  have ht_pos : 0 < t := by
    have hG : 0 ≤ ivVecNorm p.1 := ivVecNorm_nonneg p.1
    linarith [p.2.2]
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) t
  have hy0 : y 0 = t := by simp [y]
  have hynorm : ‖y‖ = t := by rw [PiLp.norm_single, Real.norm_of_nonneg ht_pos.le]
  have hmem := (mem_ghWeakSubdiff Ψ univ 0 p).mp hp y (mem_univ y)
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hΨy : Ψ y = NonemptyInterval.pure (-t ^ 2) := by simp [Ψ, hy0]
  rw [sub_zero, hynorm, hΨ0, NonemptyInterval.markovSub_zero, hΨy] at hmem
  have hlow := compLe_markovSub_right (c := NonemptyInterval.pure (p.2.1 * t))
    (pure_neg_norm_mul_ivVecNorm_compLe_ivDot y p.1)
  rw [hynorm, NonemptyInterval.markovSub_pure] at hlow
  have hle := NonemptyInterval.compLe_trans hlow hmem
  rw [NonemptyInterval.compLe_pure_iff] at hle
  have hprod : t * (t - (ivVecNorm p.1 + p.2.1)) = t := by
    change t * (ivVecNorm p.1 + p.2.1 + 1 - (ivVecNorm p.1 + p.2.1)) = t
    ring
  nlinarith [ht_pos, hprod]

/-- Counterexample showing the `gH`-weak subdifferential of a `gH`-Fréchet differentiable function
need not equal that of its linearization: `Ψ y = [-(y 0)^2, -(y 0)^2]` has `gH`-Fréchet derivative
`0` at `0`, yet `∂^w Ψ(0)` differs from the `gH`-weak subdifferential of `z ↦ 0^T ⊙ z` at `0`. -/
theorem not_ghWeakSubdiff_linearization_eq :
    ∃ Ψ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ,
      HasGHFrechetDerivAt Ψ 0 univ 0 ∧
      ghWeakSubdiff Ψ univ 0 ≠
        ghWeakSubdiff (fun z ↦ ivDot z (0 : Fin 1 → NonemptyInterval ℝ))
          ((fun z ↦ (0 : EuclideanSpace ℝ (Fin 1)) + z) ⁻¹' univ) 0 := by
  obtain ⟨Ψ, hderiv, hlin_ne, hΨ_empty⟩ := not_ghWeakSubdiff_nonempty_iff_linearization
  exact ⟨Ψ, hderiv, fun heq ↦ hΨ_empty (heq ▸ hlin_ne)⟩

/-- Inclusion of the `gH`-weak subdifferential into that of the `gH`-Fréchet linearization: if `Ψ`
is `gH`-Fréchet differentiable at `u` with derivative `G`, then `∂^w Ψ(u)` is contained in the
`gH`-weak subdifferential of `z ↦ G^T ⊙ z` on `{z | u + z ∈ Y}` at `0`. -/
theorem ghWeakSubdiff_subset_linearization {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)}
    (hderiv : HasGHFrechetDerivAt Ψ G Y u) :
    ghWeakSubdiff Ψ Y u ⊆
      ghWeakSubdiff (fun z ↦ ivDot z G) ((fun z ↦ u + z) ⁻¹' Y) 0 := by
  intro p hp
  rw [mem_ghWeakSubdiff]
  intro z _
  rw [sub_zero, ivDot_zero_left, NonemptyInterval.markovSub_zero]
  exact compLe_ivDot_of_mem_ghWeakSubdiff hderiv hp z

/-- Equality of the `gH`-weak subdifferential with that of its `gH`-Fréchet linearization under a
lower supporting inequality: if `Ψ` is `gH`-Fréchet differentiable at `u` with derivative `G` and
`G^T ⊙ (y - u) ≤ᵢ Ψ y ⊖_{gH} Ψ u` for all `y ∈ Y`, then `∂^w Ψ(u)` equals the `gH`-weak
subdifferential of `z ↦ G^T ⊙ z` on `{z | u + z ∈ Y}` at `0`. -/
theorem ghWeakSubdiff_eq_linearization_of_support {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)}
    (hderiv : HasGHFrechetDerivAt Ψ G Y u)
    (hsup : ∀ y ∈ Y,
      NonemptyInterval.compLe (ivDot (y - u) G) (NonemptyInterval.markovSub (Ψ y) (Ψ u))) :
    ghWeakSubdiff Ψ Y u =
      ghWeakSubdiff (fun z ↦ ivDot z G) ((fun z ↦ u + z) ⁻¹' Y) 0 := by
  refine Subset.antisymm (ghWeakSubdiff_subset_linearization hderiv) ?_
  intro p hp
  rw [mem_ghWeakSubdiff] at hp ⊢
  intro y hy
  have hz : y - u ∈ (fun z ↦ u + z) ⁻¹' Y := by simpa [mem_preimage] using hy
  have hlin := hp (y - u) hz
  rw [sub_zero, ivDot_zero_left, NonemptyInterval.markovSub_zero] at hlin
  exact NonemptyInterval.compLe_trans hlin (hsup y hy)

/-- Equality of the `gH`-weak subdifferential with that of its linear part when
`Ψ y ⊖_{gH} Ψ u = G^T ⊙ (y - u)` holds on `Y`. -/
theorem ghWeakSubdiff_eq_linearization_of_exact {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)}
    (hexact : ∀ y ∈ Y, NonemptyInterval.markovSub (Ψ y) (Ψ u) = ivDot (y - u) G) :
    ghWeakSubdiff Ψ Y u =
      ghWeakSubdiff (fun z ↦ ivDot z G) ((fun z ↦ u + z) ⁻¹' Y) 0 := by
  ext p
  rw [mem_ghWeakSubdiff, mem_ghWeakSubdiff]
  constructor
  · intro hp z hz
    have hmem := hp (u + z) hz
    rw [add_sub_cancel_left, hexact (u + z) hz, add_sub_cancel_left] at hmem
    simpa [sub_zero] using hmem
  · intro hp y hy
    have hz : y - u ∈ (fun z ↦ u + z) ⁻¹' Y := by simpa [mem_preimage] using hy
    have hmem := hp (y - u) hz
    simpa [sub_zero, ← hexact y hy] using hmem

/-- Supremum characterization at a weak efficient point: if `Φ` is `gH`-Fréchet differentiable at
`u` and `u` is a weak efficient point of `Φ` on `Y`, then for every `y ∈ Y`, the extended interval
supremum of `{G^T ⊙ (y - u) ⊖_{gH} c ‖y - u‖ : (G, c) ∈ ∂^w Φ(u)}` equals `0`. -/
theorem isExtSup_ghWeakSubdiff_zero_of_isWeakEfficientPoint {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {G : Fin n → NonemptyInterval ℝ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)}
    (hderiv : HasGHFrechetDerivAt Φ G Y u)
    (heff : IsWeakEfficientPoint Φ Y u) :
    ∀ y ∈ Y,
      IsExtSup
        {X : ExtendedInterval | ∃ p ∈ ghWeakSubdiff Φ Y u,
          X = .finite (NonemptyInterval.markovSub (ivDot (y - u) p.1)
            (NonemptyInterval.pure (p.2.1 * ‖y - u‖)))}
        (.finite 0) := by
  have hG : G = 0 := eq_zero_of_hasGHFrechetDerivAt_of_isWeakEfficientPoint hderiv heff
  have h0mem : ((0 : Fin n → NonemptyInterval ℝ), ⟨0, le_rfl⟩) ∈ ghWeakSubdiff Φ Y u := by
    rw [mem_ghWeakSubdiff]
    intro z hz
    simp only [ivDot_zero_right, zero_mul, NonemptyInterval.pure_zero,
      NonemptyInterval.markovSub_zero]
    exact (compLe_iff_zero_compLe_markovSub _ _).mp (((isWeakEfficientPoint_def _ _ _).mp heff).2
      z hz)
  intro y hy
  rw [isExtSup_def, isExtUpperBound_def]
  constructor
  · rintro X ⟨p, hp, rfl⟩
    rw [compLeExt_finite_iff]
    have hlin := ghWeakSubdiff_subset_linearization hderiv hp
    have hz : y - u ∈ (fun z ↦ u + z) ⁻¹' Y := by simpa [mem_preimage] using hy
    have hsub := (mem_ghWeakSubdiff _ _ _ _).mp hlin (y - u) hz
    simpa [hG] using hsub
  · intro Z hZ
    rw [isExtUpperBound_def] at hZ
    exact hZ (.finite 0) ⟨((0 : Fin n → NonemptyInterval ℝ), ⟨0, le_rfl⟩), h0mem, by simp⟩

end Papers.arxiv_2210_01387
