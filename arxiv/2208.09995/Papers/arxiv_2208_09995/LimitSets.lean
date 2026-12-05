module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, Jiandong Zhu, "A
   Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
   nonidentical Kuramoto oscillators", arXiv:2208.09995, https://arxiv.org/abs/2208.09995v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, and Jiandong Zhu,
"A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
nonidentical Kuramoto oscillators", arXiv:2208.09995 (v1), https://arxiv.org/abs/2208.09995v1.
Original paper copyright (c) 2022 Yushi Shi, Ting Li, and Jiandong Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Analysis.Real.DiniDeriv
public import Papers.arxiv_2208_09995.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.OmegaLimitCompact
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Positive Limit Sets, LaSalle's Invariance Principle, and Dini Minima

Dynamical-systems foundations, positive limit set invariance, LaSalle's invariance principle, and
Dini right-derivatives of finite pointwise minima from Yushi Shi, Ting Li, and Jiandong Zhu,
*A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
nonidentical Kuramoto oscillators* (`arXiv:2208.09995v1`), formalized under standard Lean axioms:

1. **Local Lipschitz uniqueness and invariance**: forward uniqueness on `[0, ∞)` and two-sided
   uniqueness on `ℝ` for locally Lipschitz autonomous ODEs on arbitrary subsets `D ⊆ E`, simplifying
   `IsInvariantSet` and `IsPosInvariantSet` to solution existence.
2. **Positive limit set compactness, invariance, approach, and open-domain boundary behavior**:
   precompact tail-closure theorem on arbitrary real normed spaces, bounded-trajectory corollaries
   on proper normed spaces under `closure (x '' Set.Ici 0) ⊆ D` and unconditionally on `Set.univ`,
   plus a counterexample on `(0, 2) ⊂ ℝ¹` showing that without `closure (x '' Set.Ici 0) ⊆ D` the
   limit set can meet `∂D`.
3. **LaSalle's invariance principle**: on any real normed space, every forward solution starting in
   a compact positively invariant `C ⊆ D` where a `C¹` function `V` satisfies
   `fderiv ℝ V y (f y) ≤ 0` approaches `largestInvariantSetIn D f {y ∈ C | fderiv ℝ V y (f y) = 0}`.
4. **Dini right-derivative and monotonicity of finite pointwise minima**: active-index formula for
   the classical right derivative and upper right Dini derivative of `S.inf'` and monotonicity
   criteria on `[a, ∞)` and `[a, b]`.

## Main declarations

* `Papers.arxiv_2208_09995.eqOn_Ici_of_isForwardODESolution_of_locallyLipschitzOn`,
  `Papers.arxiv_2208_09995.eq_of_isODESolution_of_locallyLipschitzOn`,
  `Papers.arxiv_2208_09995.isInvariantSet_iff_exists_of_locallyLipschitzOn`,
  `Papers.arxiv_2208_09995.isPosInvariantSet_iff_exists_of_locallyLipschitzOn`,
  `Papers.arxiv_2208_09995.positiveLimitSet_subset_closure_image_Ici`,
  `Papers.arxiv_2208_09995.positiveLimitSet_compact_invariant_of_isCompact_closure`,
  `Papers.arxiv_2208_09995.positiveLimitSet_compact_invariant_of_closure_subset`,
  `Papers.arxiv_2208_09995.positiveLimitSet_compact_invariant_univ`,
  `Papers.arxiv_2208_09995.not_isInvariantSet_positiveLimitSet_open_domain`,
  `Papers.arxiv_2208_09995.approachesSet_largestInvariantSetIn_of_lasalle`.
* `Papers.arxiv_2208_09995.hasDerivWithinAt_Ioi_finset_inf'`,
  `Papers.arxiv_2208_09995.le_upperRightDini_finset_inf'`,
  `Papers.arxiv_2208_09995.monotoneOn_finset_inf'_of_active_deriv_nonneg`,
  `Papers.arxiv_2208_09995.monotoneOn_finset_inf'_Icc_of_active_deriv_nonneg`.

## Source correspondence

* Section 2 (`Shi_Zhu_820.tex`, lines 126–155): Eq. `\label{eqn001}`
  and Definition 1 (`eqOn_Ici_of_isForwardODESolution_of_locallyLipschitzOn`,
  `eq_of_isODESolution_of_locallyLipschitzOn`, `isInvariantSet_iff_exists_of_locallyLipschitzOn`,
  `isPosInvariantSet_iff_exists_of_locallyLipschitzOn`), `\label{lem1}`
  (`positiveLimitSet_subset_closure_image_Ici`,
  `positiveLimitSet_compact_invariant_of_isCompact_closure`,
  `positiveLimitSet_compact_invariant_of_closure_subset`, `positiveLimitSet_compact_invariant_univ`,
  `not_isInvariantSet_positiveLimitSet_open_domain`), `\label{prop1}`
  (`approachesSet_largestInvariantSetIn_of_lasalle`).
* Section 3 (lines 359–377): active-index Dini derivative and monotonicity of finite pointwise
  minima (`hasDerivWithinAt_Ioi_finset_inf'`, `le_upperRightDini_finset_inf'`,
  `monotoneOn_finset_inf'_of_active_deriv_nonneg`,
  `monotoneOn_finset_inf'_Icc_of_active_deriv_nonneg`).

## Formalization notes

* In `\label{lem1}` (`Shi_Zhu_820.tex`, lines 147–150, citing Lemma 4.1 of Khalil 2002), on a
  proper open domain `D ⊂ ℝⁿ`, a bounded forward solution `x(t) ∈ D` (`t ≥ 0`) may approach `∂D`,
  so `positiveLimitSet x` can fail `IsInvariantSet D f (positiveLimitSet x)` (formalization note
  witnessed on `D = (0, 2) ⊂ ℝ¹` with `f(x) = -x` and `x(t) = e^{-t}` in
  `Papers.arxiv_2208_09995.not_isInvariantSet_positiveLimitSet_open_domain`). Adding
  `closure (x '' Set.Ici 0) ⊆ D`
  (`Papers.arxiv_2208_09995.positiveLimitSet_compact_invariant_of_closure_subset`) restores
  two-sided invariance on general `D`, and holds automatically on `Set.univ`
  (`Papers.arxiv_2208_09995.positiveLimitSet_compact_invariant_univ`) and on
  compact `C ⊆ D` (`Papers.arxiv_2208_09995.approachesSet_largestInvariantSetIn_of_lasalle`).
-/

public section

namespace Papers.arxiv_2208_09995

open Filter Matrix Set Topology

/-! ### 1. Local Lipschitz ODE Uniqueness and Invariance Simplification -/

section LocallyLipschitzUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma locallyLipschitzOn_neg {D : Set E} {f : E → E} (hf : LocallyLipschitzOn D f) :
    LocallyLipschitzOn D (-f) := fun x hx ↦ by
  obtain ⟨L, s, hs, hLs⟩ := hf hx
  refine ⟨L, s, hs, lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_⟩
  simpa only [Pi.neg_apply, dist_neg_neg] using lipschitzOnWith_iff_dist_le_mul.mp hLs y hy z hz

/-- **Forward uniqueness for locally Lipschitz autonomous ODEs**: if `f : E → E` is locally
Lipschitz on `D ⊆ E`, then any two forward solutions `x, y : ℝ → E` of `x' = f(x)` in `D` with
`x 0 = y 0` agree on `[0, ∞)`. -/
theorem eqOn_Ici_of_isForwardODESolution_of_locallyLipschitzOn {D : Set E} {f : E → E}
    (hf : LocallyLipschitzOn D f) {x y : ℝ → E}
    (hx : IsForwardODESolution D f x) (hy : IsForwardODESolution D f y) (h0 : x 0 = y 0) :
    EqOn x y (Ici 0) := by
  rw [isForwardODESolution_iff] at hx hy
  intro T (hT : 0 ≤ T)
  have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht ↦
    (hx t ht.1).2.continuousWithinAt.mono Icc_subset_Ici_self
  have hy_cont : ContinuousOn y (Icc 0 T) := fun t ht ↦
    (hy t ht.1).2.continuousWithinAt.mono Icc_subset_Ici_self
  let K : Set E := x '' Icc 0 T ∪ y '' Icc 0 T
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hx_cont).union
    (isCompact_Icc.image_of_continuousOn hy_cont)
  have hKD : K ⊆ D := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩); exacts [(hx t ht.1).1, (hy t ht.1).1]
  obtain ⟨L, hL⟩ := (hf.mono hKD).exists_lipschitzOnWith_of_compact hK
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ f) (s := fun _ ↦ K) (K := L)
    (fun _ _ ↦ hL) hx_cont (fun t ht ↦ (hx t ht.1).2.mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hy_cont (fun t ht ↦ (hy t ht.1).2.mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h0 ⟨hT, le_rfl⟩

/-- **Two-sided uniqueness for locally Lipschitz autonomous ODEs**: if `f : E → E` is locally
Lipschitz on `D ⊆ E`, then any two global solutions `x, y : ℝ → E` of `x' = f(x)` in `D` with
`x 0 = y 0` are equal on all of `ℝ`. -/
theorem eq_of_isODESolution_of_locallyLipschitzOn {D : Set E} {f : E → E}
    (hf : LocallyLipschitzOn D f) {x y : ℝ → E}
    (hx : IsODESolution D f x) (hy : IsODESolution D f y) (h0 : x 0 = y 0) :
    x = y := by
  have hrev : ∀ z : ℝ → E, IsODESolution D f z → IsForwardODESolution D (-f) (fun t ↦ z (-t)) :=
    fun z hz ↦ isForwardODESolution_iff.mpr fun t _ ↦ by
      have hzt := isODESolution_iff.mp hz (-t)
      have hd : HasDerivAt (fun u ↦ z (-u)) (-f (z (-t))) t := by
        simpa [Function.comp_def] using hzt.2.scomp t (hasDerivAt_neg t)
      exact ⟨hzt.1, hd.hasDerivWithinAt⟩
  have hfwd := eqOn_Ici_of_isForwardODESolution_of_locallyLipschitzOn hf
    hx.isForwardODESolution hy.isForwardODESolution h0
  have hbwd := eqOn_Ici_of_isForwardODESolution_of_locallyLipschitzOn (locallyLipschitzOn_neg hf)
    (hrev x hx) (hrev y hy) (by simpa using h0)
  ext t; rcases le_total 0 t with ht | ht; · exact hfwd ht
  · simpa using hbwd (neg_nonneg.mpr ht)

/-- Under `LocallyLipschitzOn D f`, `M` is an invariant set for `x' = f(x)` on `D` if and only if
`M ⊆ D` and every initial state in `M` admits a two-sided solution remaining in `M`. -/
theorem isInvariantSet_iff_exists_of_locallyLipschitzOn {D M : Set E} {f : E → E}
    (hf : LocallyLipschitzOn D f) :
    IsInvariantSet D f M ↔ M ⊆ D ∧ ∀ x₀ ∈ M, ∃ x : ℝ → E, x 0 = x₀ ∧ IsODESolution M f x := by
  rw [isInvariantSet_iff]
  refine ⟨fun ⟨hMD, hex, _⟩ ↦ ⟨hMD, hex⟩, fun ⟨hMD, hex⟩ ↦ ⟨hMD, hex, fun x hx hx0 t ↦ ?_⟩⟩
  obtain ⟨y, hy0, hy⟩ := hex (x 0) hx0
  exact eq_of_isODESolution_of_locallyLipschitzOn hf hx (hy.mono hMD) hy0.symm ▸
    (isODESolution_iff.mp hy t).1

/-- Under `LocallyLipschitzOn D f`, `M` is a positively invariant set for `x' = f(x)` on `D` if and
only if `M ⊆ D` and every initial state in `M` admits a forward solution remaining in `M`. -/
theorem isPosInvariantSet_iff_exists_of_locallyLipschitzOn {D M : Set E} {f : E → E}
    (hf : LocallyLipschitzOn D f) :
    IsPosInvariantSet D f M ↔
      M ⊆ D ∧ ∀ x₀ ∈ M, ∃ x : ℝ → E, x 0 = x₀ ∧ IsForwardODESolution M f x := by
  rw [isPosInvariantSet_iff]
  refine ⟨fun ⟨hMD, hex, _⟩ ↦ ⟨hMD, hex⟩, fun ⟨hMD, hex⟩ ↦ ⟨hMD, hex, fun x hx hx0 t ht ↦ ?_⟩⟩
  obtain ⟨y, hy0, hy⟩ := hex (x 0) hx0
  exact eqOn_Ici_of_isForwardODESolution_of_locallyLipschitzOn hf hx (hy.mono hMD) hy0.symm ht ▸
    (isForwardODESolution_iff.mp hy t ht).1

end LocallyLipschitzUniqueness

/-! ### 2. Positive Limit Set Compactness, Invariance, Approach, and Open-Domain Sharpness -/

section PositiveLimitSetInvariance

/-- Every positive limit point of a curve `x : ℝ → X` in a topological space belongs to the forward
image closure `closure (x '' Set.Ici 0)`. -/
theorem positiveLimitSet_subset_closure_image_Ici {X : Type*} [TopologicalSpace X] (x : ℝ → X) :
    positiveLimitSet x ⊆ closure (x '' Ici 0) := fun _ hη ↦ by
  obtain ⟨t, ht, hlim⟩ := mem_positiveLimitSet_iff.mp hη
  exact isClosed_closure.mem_of_tendsto hlim
    ((ht.eventually_ge_atTop 0).mono fun k hk ↦ subset_closure ⟨t k, hk, rfl⟩)

section NormedSpaceLimitSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma tendsto_shifted_of_rat_tendsto {K : Set E} (hK : IsCompact K) {x : ℝ → E}
    {η : E} (hηK : η ∈ K) (hxK : ∀ s ≥ 0, x s ∈ K) {M : ℝ}
    (hxLip : ∀ s ≥ 0, ∀ u ≥ 0, ‖x u - x s‖ ≤ M * |u - s|) {τ : ℕ → ℝ}
    (hτ_top : Tendsto τ atTop atTop) {L : ℚ → K}
    (hrat : ∀ q : ℚ, Tendsto (fun j ↦ x (τ j + (q : ℝ))) atTop (𝓝 (L q : E))) (s : ℝ) :
    ∃ y ∈ K, Tendsto (fun j ↦ x (τ j + s)) atTop (𝓝 y) := by
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let u : ℕ → E := fun j ↦ if 0 ≤ τ j + s then x (τ j + s) else η
  have hu_mem : ∀ j, u j ∈ K := fun j ↦ by dsimp [u]; split_ifs with hj; exacts [hxK _ hj, hηK]
  have hu_cauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    have hrad : 0 < ε / (3 * max M 1) := div_pos hε (mul_pos (by norm_num) hM'pos)
    obtain ⟨q, hsq, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right s hrad)
    have hq_abs : |s - (q : ℝ)| < ε / (3 * max M 1) := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hsq)]; linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
      ((tendsto_atTop_add_const_right atTop s hτ_top).eventually_ge_atTop 0).and
        ((tendsto_atTop_add_const_right atTop (q : ℝ) hτ_top).eventually_ge_atTop 0)
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp (hrat q).cauchySeq (ε / 3) (by positivity)
    refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
    have hm0 := hN₀ m ((le_max_left N₀ N₁).trans hm)
    have hn0 := hN₀ n ((le_max_left N₀ N₁).trans hn)
    have hstep : ∀ j, 0 ≤ τ j + s → 0 ≤ τ j + (q : ℝ) →
        dist (x (τ j + s)) (x (τ j + (q : ℝ))) < ε / 3 := fun j hjs hjq ↦ by
      rw [dist_eq_norm]
      calc ‖x (τ j + s) - x (τ j + (q : ℝ))‖
          ≤ M * |(τ j + s) - (τ j + (q : ℝ))| := hxLip _ hjq _ hjs
        _ = M * |s - (q : ℝ)| := by rw [add_sub_add_left_eq_sub]
        _ ≤ max M 1 * |s - (q : ℝ)| := mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
        _ < max M 1 * (ε / (3 * max M 1)) := mul_lt_mul_of_pos_left hq_abs hM'pos
        _ = ε / 3 := by have hne := hM'pos.ne'; field_simp [hne]
    rw [show u m = x (τ m + s) from ite_eq_left hm0.1,
      show u n = x (τ n + s) from ite_eq_left hn0.1]
    have h3 : dist (x (τ n + (q : ℝ))) (x (τ n + s)) < ε / 3 := by
      rw [dist_comm]; exact hstep n hn0.1 hn0.2
    linarith [dist_triangle4 (x (τ m + s)) (x (τ m + (q : ℝ))) (x (τ n + (q : ℝ))) (x (τ n + s)),
      hstep m hm0.1 hm0.2, hN₁ m ((le_max_right N₀ N₁).trans hm) n ((le_max_right N₀ N₁).trans hn)]
  obtain ⟨y, hyK, hy⟩ := cauchySeq_tendsto_of_isComplete hK.isComplete hu_mem hu_cauchy
  exact ⟨y, hyK, hy.congr' <|
    ((tendsto_atTop_add_const_right atTop s hτ_top).eventually_ge_atTop 0).mono fun _ hj ↦
      ite_eq_left hj⟩

private lemma hasDerivAt_limit_of_shifted_ode {K : Set E} {f : E → E} (hf : ContinuousOn f K)
    {x z : ℝ → E} (hxK : ∀ s ≥ 0, x s ∈ K)
    (hx_deriv : ∀ s ≥ 0, HasDerivWithinAt x (f (x s)) (Ici 0) s)
    {M : ℝ} (hxLip : ∀ s ≥ 0, ∀ u ≥ 0, ‖x u - x s‖ ≤ M * |u - s|) {τ : ℕ → ℝ}
    (hτ_top : Tendsto τ atTop atTop) (hzK : ∀ s : ℝ, z s ∈ K)
    (hz_lim : ∀ s : ℝ, Tendsto (fun j ↦ x (τ j + s)) atTop (𝓝 (z s))) (s : ℝ) :
    HasDerivAt z (f (z s)) s := by
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hfδ₁⟩ := Metric.continuousOn_iff.mp hf (z s) (hzK s) ε hε
  set δ : ℝ := min 1 (δ₁ / (2 * max M 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_atTop_add_const_right atTop s hτ_top).eventually_ge_atTop 2)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hz_lim s) (δ₁ / 2) (half_pos hδ₁)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, lt_min zero_lt_one (div_pos hδ₁ (mul_pos zero_lt_two hM'pos)), fun u hu ↦ ?_⟩
  have hus_lt : |u - s| < δ := by simpa [Real.dist_eq] using hu
  have hbound : ∀ j ≥ max N₀ N₁,
      ‖x (τ j + u) - x (τ j + s) - (u - s) • f (z s)‖ ≤ ε * ‖u - s‖ := fun j hj ↦ by
    have hj0 : 2 ≤ τ j + s := hN₀ j ((le_max_left N₀ N₁).trans hj)
    have hj1 : dist (x (τ j + s)) (z s) < δ₁ / 2 := hN₁ j ((le_max_right N₀ N₁).trans hj)
    let fj : ℝ → E := fun r ↦ x (τ j + r) - r • f (z s)
    have hr_diff : ∀ r ∈ uIcc s u, |r - s| ≤ |u - s| := fun r hr ↦ by
      rcases le_total s u with hsu | hus
      · rw [uIcc_of_le hsu] at hr
        rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr hsu)]
        linarith [hr.2]
      · rw [uIcc_of_ge hus] at hr
        rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (sub_nonpos.mpr hus)]
        linarith [hr.1]
    have hr_pos : ∀ r ∈ uIcc s u, 0 < τ j + r := fun r hr ↦ by
      have h1 : |r - s| < 1 := (hr_diff r hr).trans_lt (hus_lt.trans_le (min_le_left _ _))
      linarith [(abs_lt.mp h1).1]
    have hfj_deriv : ∀ r ∈ uIcc s u,
        HasDerivWithinAt fj (f (x (τ j + r)) - f (z s)) (uIcc s u) r := fun r hr ↦ by
      have hpos := hr_pos r hr
      have hcomp : HasDerivAt (fun v ↦ x (τ j + v)) (f (x (τ j + r))) r := by
        simpa [Function.comp_def] using ((hx_deriv (τ j + r) hpos.le).hasDerivAt
          (Ici_mem_nhds hpos)).scomp r ((hasDerivAt_id r).const_add (τ j))
      have hlin : HasDerivAt (fun v : ℝ ↦ v • f (z s)) (f (z s)) r := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const (f (z s))
      exact (hcomp.sub hlin).hasDerivWithinAt
    have hfj_le : ∀ r ∈ uIcc s u, ‖f (x (τ j + r)) - f (z s)‖ ≤ ε := fun r hr ↦ by
      have hpos := (hr_pos r hr).le
      have hrs_lip : |r - s| < δ₁ / (2 * max M 1) :=
        (hr_diff r hr).trans_lt (hus_lt.trans_le (min_le_right _ _))
      have hdist : dist (x (τ j + r)) (z s) < δ₁ := by
        rw [dist_eq_norm] at hj1 ⊢
        calc ‖x (τ j + r) - z s‖
            ≤ ‖x (τ j + r) - x (τ j + s)‖ + ‖x (τ j + s) - z s‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ M * |(τ j + r) - (τ j + s)| + ‖x (τ j + s) - z s‖ :=
              add_le_add_left (hxLip _ (by linarith) _ hpos) _
          _ = M * |r - s| + ‖x (τ j + s) - z s‖ := by rw [add_sub_add_left_eq_sub]
          _ ≤ max M 1 * |r - s| + ‖x (τ j + s) - z s‖ :=
              add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)) _
          _ ≤ max M 1 * (δ₁ / (2 * max M 1)) + ‖x (τ j + s) - z s‖ :=
              add_le_add_left (mul_le_mul_of_nonneg_left hrs_lip.le hM'pos.le) _
          _ < max M 1 * (δ₁ / (2 * max M 1)) + δ₁ / 2 := add_lt_add_of_le_of_lt le_rfl hj1
          _ = δ₁ := by have hne := hM'pos.ne'; field_simp [hne]; ring
      simpa only [dist_eq_norm] using (hfδ₁ (x (τ j + r)) (hxK _ hpos) hdist).le
    have hmvi := (convex_uIcc s u).norm_image_sub_le_of_norm_hasDerivWithin_le
      hfj_deriv hfj_le left_mem_uIcc right_mem_uIcc
    rwa [show fj u - fj s = x (τ j + u) - x (τ j + s) - (u - s) • f (z s) by
      simp only [fj, sub_smul]; abel] at hmvi
  exact le_of_tendsto ((((hz_lim u).sub (hz_lim s)).sub_const _).norm)
    (eventually_atTop.mpr ⟨max N₀ N₁, hbound⟩)

private lemma exists_isODESolution_positiveLimitSet_of_isCompact_closure
    {D : Set E} {f : E → E} {x : ℝ → E} (hf : ContinuousOn f (closure (x '' Ici 0)))
    (hx : IsForwardODESolution D f x) (hcomp : IsCompact (closure (x '' Ici 0)))
    {η : E} (hη : η ∈ positiveLimitSet x) :
    ∃ z : ℝ → E, z 0 = η ∧ IsODESolution (positiveLimitSet x) f z := by
  let K : Set E := closure (x '' Ici 0)
  have hηK : η ∈ K := positiveLimitSet_subset_closure_image_Ici x hη
  have hxK : ∀ s ≥ 0, x s ∈ K := fun s hs ↦ subset_closure ⟨s, hs, rfl⟩
  have hx_deriv : ∀ s ≥ 0, HasDerivWithinAt x (f (x s)) (Ici 0) s :=
    fun s hs ↦ (isForwardODESolution_iff.mp hx s hs).2
  obtain ⟨M, hfM⟩ := (hcomp.image_of_continuousOn hf).isBounded.exists_norm_le
  have hxLip : ∀ s ≥ 0, ∀ u ≥ 0, ‖x u - x s‖ ≤ M * |u - s| := fun s hs u hu ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hx_deriv
        (fun r hr ↦ hfM (f (x r)) ⟨x r, hxK r hr, rfl⟩) hs hu
  obtain ⟨t₀, ht₀_top, ht₀_lim⟩ := mem_positiveLimitSet_iff.mp hη
  have : CompactSpace K := isCompact_iff_compactSpace.mp hcomp
  let p : ℕ → ℚ → K := fun k q ↦
    if h : 0 ≤ t₀ k + (q : ℝ) then ⟨x (t₀ k + (q : ℝ)), hxK _ h⟩ else ⟨η, hηK⟩
  obtain ⟨L, φ, hφ, hφ_lim⟩ := CompactSpace.tendsto_subseq p
  let τ : ℕ → ℝ := fun j ↦ t₀ (φ j)
  have hτ_top : Tendsto τ atTop atTop := ht₀_top.comp hφ.tendsto_atTop
  have hrat : ∀ q : ℚ, Tendsto (fun j ↦ x (τ j + (q : ℝ))) atTop (𝓝 (L q : E)) := fun q ↦ by
    refine (continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) q)).congr'
      ?_
    filter_upwards [(tendsto_atTop_add_const_right atTop (q : ℝ) hτ_top).eventually_ge_atTop 0]
      with j hj
    dsimp [p, τ]; rw [dite_eq_left hj]
  have hconv := tendsto_shifted_of_rat_tendsto hcomp hηK hxK hxLip hτ_top hrat
  let z : ℝ → E := fun s ↦ limUnder atTop (fun j ↦ x (τ j + s))
  have hz_prop : ∀ s : ℝ, z s ∈ K ∧ Tendsto (fun j ↦ x (τ j + s)) atTop (𝓝 (z s)) := fun s ↦ by
    obtain ⟨y, hyK, hy⟩ := hconv s
    have heq : z s = y := hy.limUnder_eq
    exact ⟨heq ▸ hyK, heq ▸ hy⟩
  have hz0 : z 0 = η := by
    have h0 : Tendsto (fun j ↦ x (τ j)) atTop (𝓝 (z 0)) := by
      simpa only [add_zero] using (hz_prop 0).2
    exact tendsto_nhds_unique h0 (ht₀_lim.comp hφ.tendsto_atTop)
  exact ⟨z, hz0, isODESolution_iff.mpr fun s ↦
    ⟨mem_positiveLimitSet_iff.mpr
      ⟨fun j ↦ τ j + s, tendsto_atTop_add_const_right atTop s hτ_top, (hz_prop s).2⟩,
    hasDerivAt_limit_of_shifted_ode hf hxK hx_deriv hxLip hτ_top
      (fun r ↦ (hz_prop r).1) (fun r ↦ (hz_prop r).2) s⟩⟩

/-- **Precompact positive limit set theorem**: on any real normed space `E`, if `f : E → E` is
locally Lipschitz on `D`, `x` is a forward solution of `x' = f(x)` in `D`, and the forward-orbit
closure `closure (x '' Set.Ici 0)` is compact and contained in `D`, then `positiveLimitSet x` is
nonempty, compact, invariant for `x' = f(x)` on `D`, and approached by `x` as `t → +∞`. -/
theorem positiveLimitSet_compact_invariant_of_isCompact_closure
    {D : Set E} {f : E → E} {x : ℝ → E}
    (hf : LocallyLipschitzOn D f) (hx : IsForwardODESolution D f x)
    (hcomp : IsCompact (closure (x '' Ici 0))) (hsub : closure (x '' Ici 0) ⊆ D) :
    (positiveLimitSet x).Nonempty ∧ IsCompact (positiveLimitSet x) ∧
      IsInvariantSet D f (positiveLimitSet x) ∧ ApproachesSet x (positiveLimitSet x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [positiveLimitSet_eq_omegaLimitSet]
    exact ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp
  · rw [positiveLimitSet_eq_omegaLimitSet]
    exact ODE.isCompact_omegaLimitSet_of_isCompact_closure hcomp
  · rw [isInvariantSet_iff_exists_of_locallyLipschitzOn hf]
    exact ⟨(positiveLimitSet_subset_closure_image_Ici x).trans hsub, fun _ hη ↦
      exists_isODESolution_positiveLimitSet_of_isCompact_closure
        (hf.mono hsub).continuousOn hx hcomp hη⟩
  · rw [approachesSet_iff_nonempty_and_tendsto_infDist, positiveLimitSet_eq_omegaLimitSet]
    exact ⟨ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp,
      ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcomp⟩

/-- **Positive limit set theorem on proper normed spaces with interior orbit closure**: if `E` is a
proper real normed space, `f` is locally Lipschitz on `D`, `x` is a bounded forward solution of
`x' = f(x)` in `D`, and `closure (x '' Set.Ici 0) ⊆ D`, then `positiveLimitSet x` is nonempty,
compact, invariant for `x' = f(x)` on `D`, and approached by `x` as `t → +∞`. -/
theorem positiveLimitSet_compact_invariant_of_closure_subset [ProperSpace E]
    {D : Set E} {f : E → E} {x : ℝ → E}
    (hf : LocallyLipschitzOn D f) (hx : IsForwardODESolution D f x)
    (hbdd : Bornology.IsBounded (x '' Ici 0)) (hsub : closure (x '' Ici 0) ⊆ D) :
    (positiveLimitSet x).Nonempty ∧ IsCompact (positiveLimitSet x) ∧
      IsInvariantSet D f (positiveLimitSet x) ∧ ApproachesSet x (positiveLimitSet x) :=
  positiveLimitSet_compact_invariant_of_isCompact_closure hf hx hbdd.isCompact_closure hsub

/-- **Unconditional positive limit set theorem on `Set.univ`**: on a proper real normed space `E`,
every bounded forward solution `x` of a globally locally Lipschitz autonomous system `x' = f(x)` on
`Set.univ` has a nonempty, compact, invariant positive limit set approached by `x` as `t → +∞`. -/
theorem positiveLimitSet_compact_invariant_univ [ProperSpace E]
    {f : E → E} {x : ℝ → E}
    (hf : LocallyLipschitz f) (hx : IsForwardODESolution univ f x)
    (hbdd : Bornology.IsBounded (x '' Ici 0)) :
    (positiveLimitSet x).Nonempty ∧ IsCompact (positiveLimitSet x) ∧
      IsInvariantSet univ f (positiveLimitSet x) ∧ ApproachesSet x (positiveLimitSet x) :=
  positiveLimitSet_compact_invariant_of_closure_subset hf.locallyLipschitzOn hx hbdd (subset_univ _)

end NormedSpaceLimitSet

/-- **Open-domain boundary witness**: on the open connected interval
`D = {y ∈ ℝ¹ | 0 < y 0 ∧ y 0 < 2}`, the linear contraction `f(y) = -y` is locally Lipschitz on `D`
and `x(t) = e^{-t} e_0` is a bounded forward solution remaining in `D` for all `t ≥ 0`, yet
`positiveLimitSet x = {0}` lies on `∂D` and is not an invariant subset of `D`. -/
theorem not_isInvariantSet_positiveLimitSet_open_domain :
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 < y 0 ∧ y 0 < 2}
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y ↦ -y
    let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ Real.exp (-t) • EuclideanSpace.single 0 (1 : ℝ)
    IsOpen D ∧ IsConnected D ∧ LocallyLipschitzOn D f ∧ IsForwardODESolution D f x ∧
      Bornology.IsBounded (x '' Ici 0) ∧ positiveLimitSet x = {0} ∧
      ¬ IsInvariantSet D f (positiveLimitSet x) := by
  intro D f x
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_apply : e₀ 0 = 1 := by simp [e₀]
  have hD_eq : D = (EuclideanSpace.proj 0) ⁻¹' Ioo 0 2 := rfl
  have hD_open : IsOpen D := hD_eq ▸ isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous
  have hD_conn : IsConnected D :=
    (hD_eq ▸ (convex_Ioo (0 : ℝ) 2).is_linear_preimage (EuclideanSpace.proj 0).isLinear).isConnected
      ⟨e₀, by simp [D, he₀_apply]⟩
  have hf_lip : LocallyLipschitzOn D f :=
    LipschitzWith.id.neg.locallyLipschitz.locallyLipschitzOn
  have hx_sol : IsForwardODESolution D f x := isForwardODESolution_iff.mpr fun t (ht : 0 ≤ t) ↦ by
    have hxt0 : x t 0 = Real.exp (-t) := by change Real.exp (-t) * e₀ 0 = _; rw [he₀_apply, mul_one]
    have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hderiv : HasDerivAt x (f (x t)) t := by simpa [x, f, e₀, neg_smul] using hexp.smul_const e₀
    exact ⟨⟨hxt0 ▸ Real.exp_pos (-t),
      hxt0 ▸ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)).trans_lt one_lt_two⟩,
      hderiv.hasDerivWithinAt⟩
  have hbdd : Bornology.IsBounded (x '' Ici 0) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨1, ?_⟩
    rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
    have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [e₀]
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t)), he₀_norm, mul_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hlim0 : Tendsto x atTop (𝓝 0) := by
    simpa [x, e₀] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).smul_const e₀
  have hL_eq : positiveLimitSet x = {0} := by
    rw [positiveLimitSet_eq_omegaLimitSet]; exact ODE.omegaLimitSet_eq_singleton_of_tendsto hlim0
  exact ⟨hD_open, hD_conn, hf_lip, hx_sol, hbdd, hL_eq, fun hinv ↦
    lt_irrefl (0 : ℝ) (hinv.subset (hL_eq ▸ mem_singleton 0)).1⟩

end PositiveLimitSetInvariance

/-! ### 3. LaSalle's Invariance Principle -/

section LaSalleInvariance

/-- **LaSalle's invariance principle**: on any real normed space `E`, let `D ⊆ E` be open,
`f : E → E` be locally Lipschitz on `D`, `C` be a compact positively invariant subset of `D`, and
`V : E → ℝ` be `C¹` on `D` with `fderiv ℝ V y (f y) ≤ 0` for all `y ∈ C`. Then every forward
solution `x` of `x' = f(x)` in `D` starting in `C` approaches
`largestInvariantSetIn D f {y ∈ C | fderiv ℝ V y (f y) = 0}` as `t → +∞`. -/
theorem approachesSet_largestInvariantSetIn_of_lasalle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D C : Set E} {f : E → E} {V : E → ℝ}
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f)
    (hC_comp : IsCompact C) (hC_inv : IsPosInvariantSet D f C)
    (hV : ContDiffOn ℝ 1 V D) (hdV : ∀ y ∈ C, fderiv ℝ V y (f y) ≤ 0)
    {x : ℝ → E} (hx : IsForwardODESolution D f x) (hx0 : x 0 ∈ C) :
    ApproachesSet x (largestInvariantSetIn D f {y ∈ C | fderiv ℝ V y (f y) = 0}) := by
  have hCD : C ⊆ D := hC_inv.subset
  have hxC : ∀ t ≥ 0, x t ∈ C := fun t ht ↦ hC_inv.mem_of_solution hx hx0 ht
  have hcl_sub_C : closure (x '' Ici 0) ⊆ C :=
    closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact hxC t ht) hC_comp.isClosed
  have hcomp : IsCompact (closure (x '' Ici 0)) :=
    hC_comp.of_isClosed_subset isClosed_closure hcl_sub_C
  obtain ⟨_, _, hL_inv, hL_app⟩ :=
    positiveLimitSet_compact_invariant_of_isCompact_closure hf hx hcomp (hcl_sub_C.trans hCD)
  have hV_fderiv : ∀ y ∈ C, HasFDerivAt V (fderiv ℝ V y) y := fun y hy ↦
    ((hV.contDiffAt (hD.mem_nhds (hCD hy))).differentiableAt one_ne_zero).hasFDerivAt
  have hVx_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ V (x s))
      (fderiv ℝ V (x t) (f (x t))) (Ici 0) t := fun t ht ↦
    (hV_fderiv (x t) (hxC t ht)).comp_hasDerivWithinAt t (isForwardODESolution_iff.mp hx t ht).2
  have hVx_anti : AntitoneOn (fun s ↦ V (x s)) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hVx_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hVx_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ hdV (x t) (hxC t (interior_subset ht)))
  have hV_cont_C : ContinuousOn V C := hV.continuousOn.mono hCD
  obtain ⟨m, hm⟩ := (hC_comp.image_of_continuousOn hV_cont_C).bddBelow
  have hVx_bdd : BddBelow ((fun s ↦ V (x s)) '' Ici 0) :=
    ⟨m, by rintro _ ⟨t, ht, rfl⟩; exact hm ⟨x t, hxC t ht, rfl⟩⟩
  let c : ℝ := sInf ((fun s ↦ V (x s)) '' Ici 0)
  have hVx_lim : Tendsto (fun s ↦ V (x s)) atTop (𝓝 c) := by
    have hne : ((fun s ↦ V (x s)) '' Ici 0).Nonempty := ⟨V (x 0), 0, le_rfl, rfl⟩
    refine tendsto_order.mpr ⟨fun a ha ↦ (eventually_ge_atTop 0).mono fun t ht ↦
      ha.trans_le (csInf_le hVx_bdd ⟨t, ht, rfl⟩), fun b hb ↦ ?_⟩
    obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
    exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hVx_anti ht₁ (ht₁.trans ht) ht).trans_lt hlt
  have hL_sub_C : positiveLimitSet x ⊆ C :=
    (positiveLimitSet_subset_closure_image_Ici x).trans hcl_sub_C
  have hV_const_on_L : ∀ η ∈ positiveLimitSet x, V η = c := fun η hη ↦ by
    obtain ⟨t, ht_top, ht_lim⟩ := mem_positiveLimitSet_iff.mp hη
    have h1 : Tendsto (fun k ↦ V (x (t k))) atTop (𝓝 (V η)) :=
      (hV_cont_C.continuousWithinAt (hL_sub_C hη)).tendsto.comp <|
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim <|
          (ht_top.eventually_ge_atTop 0).mono fun k hk ↦ hxC (t k) hk
    exact tendsto_nhds_unique h1 (hVx_lim.comp ht_top)
  have hL_sub_E₀ : positiveLimitSet x ⊆ {y ∈ C | fderiv ℝ V y (f y) = 0} := fun η hη ↦ by
    refine ⟨hL_sub_C hη, ?_⟩
    obtain ⟨z, hz0, hz⟩ := hL_inv.exists_solution hη
    have hVz_eq : (fun s ↦ V (z s)) = fun _ ↦ c :=
      funext fun s ↦ hV_const_on_L (z s) (isODESolution_iff.mp hz s).1
    have hd0 : HasDerivAt (fun s ↦ V (z s)) 0 0 := hVz_eq ▸ hasDerivAt_const (0 : ℝ) c
    have hd1 : HasDerivAt (fun s ↦ V (z s)) (fderiv ℝ V η (f η)) 0 := by
      simpa only [Function.comp_def, hz0] using
        (hV_fderiv (z 0) (hz0.symm ▸ hL_sub_C hη)).comp_hasDerivAt 0 (isODESolution_iff.mp hz 0).2
    exact hd1.unique hd0
  exact hL_app.mono (subset_largestInvariantSetIn hL_sub_E₀ hL_inv)

end LaSalleInvariance

/-! ### 4. Dini Right-Derivative and Monotonicity of Finite Pointwise Minima -/

section DiniFinsetInf

private lemma continuousOn_finset_inf' {ι : Type*} {S : Finset ι} (hne : S.Nonempty)
    {g : ι → ℝ → ℝ} {s : Set ℝ} (hg : ∀ i ∈ S, ContinuousOn (g i) s) :
    ContinuousOn (fun u ↦ S.inf' hne fun i ↦ g i u) s := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a T ha hT ih =>
    rw [show (fun u ↦ (Finset.cons a T ha).inf' (Finset.cons_nonempty ha) fun i ↦ g i u) =
      fun u ↦ min (g a u) (T.inf' hT fun i ↦ g i u) from funext fun u ↦ Finset.inf'_cons hT _]
    exact (hg a (Finset.mem_cons_self a T)).inf (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

/-- **Classical right derivative and upper right Dini derivative of a finite pointwise minimum**:
for a nonempty `S : Finset ι` and `g, g' : ι → ℝ → ℝ` satisfying
`HasDerivWithinAt (g i) (g' i t) (Set.Ici t) t` for every `i ∈ S`, the active index set
`active = S.filter (fun i ↦ g i t = gmin t)` at `gmin u = S.inf' hne (fun i ↦ g i u)` is nonempty,
and `gmin` has right derivative `active.inf' hact (fun i ↦ g' i t)` within `Set.Ioi t` (hence
matching `Real.upperRightDini gmin t`). -/
theorem hasDerivWithinAt_Ioi_finset_inf' {ι : Type*} {S : Finset ι} (hne : S.Nonempty)
    {g g' : ι → ℝ → ℝ} {t : ℝ}
    (hd : ∀ i ∈ S, HasDerivWithinAt (g i) (g' i t) (Ici t) t) :
    let gmin : ℝ → ℝ := fun u ↦ S.inf' hne fun i ↦ g i u
    let active : Finset ι := S.filter fun i ↦ g i t = gmin t
    ∃ hact : active.Nonempty,
      HasDerivWithinAt gmin (active.inf' hact fun i ↦ g' i t) (Ioi t) t ∧
        Real.upperRightDini gmin t = ((active.inf' hact fun i ↦ g' i t : ℝ) : EReal) := by
  classical
  intro gmin active
  obtain ⟨i₁, hi₁S, hi₁_eq⟩ := Finset.exists_mem_eq_inf' hne (fun i ↦ g i t)
  have hact : active.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨hi₁S, hi₁_eq.symm⟩⟩
  set d : ℝ := active.inf' hact (fun i ↦ g' i t)
  have hd_Ioi : ∀ i ∈ S, HasDerivWithinAt (g i) (g' i t) (Ioi t) t :=
    fun i hi ↦ (hd i hi).mono Ioi_subset_Ici_self
  have hderiv : HasDerivWithinAt gmin d (Ioi t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Ioi t ↦ lt_irrefl t h)]
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨i₀, hi₀_act, hi₀_d⟩ := Finset.exists_mem_eq_inf' hact (fun i ↦ g' i t)
      have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_act).1
      have hi₀_val : g i₀ t = gmin t := (Finset.mem_filter.mp hi₀_act).2
      have hinact : ∀ᶠ u in 𝓝[>] t, ∀ i ∈ S \ active, g i₀ u < g i u :=
        (eventually_all_finset (S \ active)).mpr fun i hi ↦ by
          have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
          have hi_ne : g i t ≠ gmin t := fun h ↦
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiS, h⟩)
          have hlt_t : g i₀ t < g i t :=
            hi₀_val ▸ lt_of_le_of_ne (Finset.inf'_le (fun j ↦ g j t) hiS) hi_ne.symm
          let m : ℝ := (g i₀ t + g i t) / 2
          have h1 : ∀ᶠ u in 𝓝[>] t, g i₀ u < m :=
            (hd_Ioi i₀ hi₀S).continuousWithinAt.eventually (Iio_mem_nhds (by dsimp [m]; linarith))
          have h2 : ∀ᶠ u in 𝓝[>] t, m < g i u :=
            (hd_Ioi i hiS).continuousWithinAt.eventually (Ioi_mem_nhds (by dsimp [m]; linarith))
          exact (h1.and h2).mono fun _ ⟨hu1, hu2⟩ ↦ hu1.trans hu2
      have hact_slope : ∀ᶠ u in 𝓝[>] t, ∀ j ∈ active, a < slope (g j) t u :=
        (eventually_all_finset active).mpr fun j hj ↦
          ((hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Ioi t ↦ lt_irrefl t h)).mp
            (hd_Ioi j (Finset.mem_filter.mp hj).1)).eventually
            (Ioi_mem_nhds (ha.trans_le (Finset.inf'_le (fun i ↦ g' i t) hj)))
      filter_upwards [hinact, hact_slope] with u hu_inact hu_slope
      obtain ⟨j, hjS, hj_eq⟩ := Finset.exists_mem_eq_inf' hne (fun i ↦ g i u)
      have hj_act : j ∈ active := by
        by_contra hnot
        exact not_lt_of_ge (hj_eq ▸ Finset.inf'_le (fun i ↦ g i u) hi₀S)
          (hu_inact j (Finset.mem_sdiff.mpr ⟨hjS, hnot⟩))
      have hslope_eq : slope gmin t u = slope (g j) t u := by
        dsimp only [gmin]
        rw [slope_def_field, slope_def_field, hj_eq, (Finset.mem_filter.mp hj_act).2]
      exact hslope_eq ▸ hu_slope j hj_act
    · obtain ⟨i₀, hi₀_act, hi₀_d⟩ := Finset.exists_mem_eq_inf' hact (fun i ↦ g' i t)
      have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_act).1
      have hb_gt : g' i₀ t < b := hi₀_d ▸ hb
      have hev := ((hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Ioi t ↦ lt_irrefl t h)).mp
        (hd_Ioi i₀ hi₀S)).eventually (Iio_mem_nhds hb_gt)
      filter_upwards [hev, self_mem_nhdsWithin] with u hu (htu : t < u)
      have hle : slope gmin t u ≤ slope (g i₀) t u := by
        rw [slope_def_field, slope_def_field, ← (Finset.mem_filter.mp hi₀_act).2]
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (Finset.inf'_le (fun i ↦ g i u) hi₀S) _) (sub_pos.mpr htu).le
      exact hle.trans_lt hu
  exact ⟨hact, hderiv, (Real.hasDerivWithinAt_Ioi_iff_dini.mp hderiv).1⟩

/-- Lower bound on `Real.upperRightDini` of a finite pointwise minimum from a common lower bound on
the derivatives of all active branches at `t`. -/
theorem le_upperRightDini_finset_inf' {ι : Type*} {S : Finset ι} (hne : S.Nonempty)
    {g g' : ι → ℝ → ℝ} {t c : ℝ}
    (hd : ∀ i ∈ S, HasDerivWithinAt (g i) (g' i t) (Ici t) t)
    (hc : ∀ i ∈ S, g i t = S.inf' hne (fun j ↦ g j t) → c ≤ g' i t) :
    (c : EReal) ≤ Real.upperRightDini (fun u ↦ S.inf' hne fun i ↦ g i u) t := by
  obtain ⟨hact, _, hdini⟩ := hasDerivWithinAt_Ioi_finset_inf' hne hd
  rw [hdini, EReal.coe_le_coe_iff]
  exact Finset.le_inf' hact _ fun i hi ↦
    hc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2

/-- **Monotonicity of a finite pointwise minimum on `[a, ∞)`**: if each `g i` (`i ∈ S`) is
continuous on `Set.Ici a`, right-differentiable at every `t ≥ a`, and has nonnegative right
derivative whenever `i` achieves `S.inf' hne (fun j ↦ g j t)`, then
`u ↦ S.inf' hne (fun i ↦ g i u)` is monotone on `Set.Ici a`. -/
theorem monotoneOn_finset_inf'_of_active_deriv_nonneg {ι : Type*} {S : Finset ι}
    (hne : S.Nonempty) {g g' : ι → ℝ → ℝ} {a : ℝ}
    (hg_cont : ∀ i ∈ S, ContinuousOn (g i) (Ici a))
    (hd : ∀ t ∈ Ici a, ∀ i ∈ S, HasDerivWithinAt (g i) (g' i t) (Ici t) t)
    (hnonneg : ∀ t ∈ Ici a, ∀ i ∈ S, g i t = S.inf' hne (fun j ↦ g j t) → 0 ≤ g' i t) :
    MonotoneOn (fun u ↦ S.inf' hne fun i ↦ g i u) (Ici a) :=
  Real.monotoneOn_of_upperRightDini_nonneg_off_countable (convex_Ici a)
    (continuousOn_finset_inf' hne hg_cont) countable_empty fun t ht ↦ by
      simpa using le_upperRightDini_finset_inf' hne (hd t ht.1) (hnonneg t ht.1)

/-- **Monotonicity of a finite pointwise minimum on `[a, b]`**: if each `g i` (`i ∈ S`) is
continuous on `Set.Icc a b`, right-differentiable at every `t ∈ Set.Ico a b`, and has nonnegative
right derivative whenever `i` achieves `S.inf' hne (fun j ↦ g j t)` on `Set.Ico a b`, then
`u ↦ S.inf' hne (fun i ↦ g i u)` is monotone on `Set.Icc a b`. -/
theorem monotoneOn_finset_inf'_Icc_of_active_deriv_nonneg {ι : Type*} {S : Finset ι}
    (hne : S.Nonempty) {g g' : ι → ℝ → ℝ} {a b : ℝ}
    (hg_cont : ∀ i ∈ S, ContinuousOn (g i) (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∀ i ∈ S, HasDerivWithinAt (g i) (g' i t) (Ici t) t)
    (hnonneg : ∀ t ∈ Ico a b, ∀ i ∈ S, g i t = S.inf' hne (fun j ↦ g j t) → 0 ≤ g' i t) :
    MonotoneOn (fun u ↦ S.inf' hne fun i ↦ g i u) (Icc a b) :=
  Real.monotoneOn_of_upperRightDini_nonneg_off_countable (convex_Icc a b)
    (continuousOn_finset_inf' hne hg_cont) (countable_singleton b) fun t ht ↦ by
      have ht_Ico : t ∈ Ico a b := ⟨ht.1.1, lt_of_le_of_ne ht.1.2 ht.2⟩
      simpa using le_upperRightDini_finset_inf' hne (hd t ht_Ico) (hnonneg t ht_Ico)

end DiniFinsetInf

end Papers.arxiv_2208_09995
