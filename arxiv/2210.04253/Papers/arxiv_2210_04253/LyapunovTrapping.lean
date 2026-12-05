module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Dolhare, Vivek Borkar, "A
   Concentration Bound for Distributed Stochastic Approximation", arXiv:2210.04253 (v1),
   https://arxiv.org/abs/2210.04253. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2210_04253.BlockTracking

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Local Krasovskii Lyapunov Trapping and Repaired Trapping Time

Formalizes the local basin Lyapunov assumptions (`\eqref{delta}`) and finite-time block-tracking
trapping argument of `Allerton-paper.tex`, Sections 3–4 (lines 277–320), localized to a basin
neighborhood `U : Set (EuclideanSpace ℝ κ)` (`B̂`) with finite-time flow drop `Δ` at horizon `T`,
`δ`-tube retention and oscillation `≤ Δ / 3`, exact target sublevel `ε_lvl + 2 * Δ / 3`, and
repaired finite-time trapping horizon `repairedTrappingTime`.

## Main declarations

* `IsAveragedLyapunov`, `IsAveragedLyapunov.of_strict_descent_on`
* `IsAveragedLyapunov.flow_mem_and_le`, `IsAveragedLyapunov.flow_drop_or_sublevel`
* `repairedTrappingTime`, `repairedTrappingTime_def`, `repairedTrappingTime_nonneg`,
  `consensus_in_sublevel_and_trapping_of_forall_tracking_lt`

## Source correspondence

* `Allerton-paper.tex` (`arXiv:2210.04253v1`), Sections 3–4 (lines 277–320):
  - Local Krasovskii Lyapunov assumptions & equation `\eqref{delta}`: `IsAveragedLyapunov`,
    `IsAveragedLyapunov.flow_drop_or_sublevel`.
  - Section 4 deterministic trapping reduction (`\eqref{main-result}`): `repairedTrappingTime`,
    `consensus_in_sublevel_and_trapping_of_forall_tracking_lt`.

## Formalization Notes

* `repairedTrappingTime` multiplies the explicit block count
  `Nat.floor (3 * max 0 (supV - ε_lvl) / (2 * Δ)) + 1` by the block-length upper bound `T_max`
  rather than using the literal formula `3 * (supV - ε) * (T + 1) / Δ` (see
  `README.md#formalization-notes`, Discrepancy 4b).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_04253

open Filter Finset Matrix ProbabilityTheory Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

section LyapunovTrapping

/-- Local Krasovskii Lyapunov structure on a basin `U : Set (EuclideanSpace ℝ κ)` (`B̂` in
`Allerton-paper.tex`, lines 277–284) up to sublevel ceiling `M_lvl`:
- on `U`, `V₀` is nonnegative and differentiable with gradient `gradV` satisfying
  `⟪gradV x, f x⟫ ≤ 0`;
- for every `x ∈ U` with `ε_lvl < V₀ x ≤ M_lvl`, the time-`T` autonomous ODE flow drops `V₀` by at
  least `Δ > 0` (`\eqref{delta}`);
- the `δ`-tube (`0 < δ`) around `{x ∈ U | V₀ x ≤ M_lvl}` stays inside `U` with oscillation
  `|V₀ x - V₀ y| ≤ Δ / 3` (`Allerton-paper.tex`, line 283). -/
structure IsAveragedLyapunov {κ : Type*} [Fintype κ]
    (f : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (U : Set (EuclideanSpace ℝ κ))
    (V₀ : EuclideanSpace ℝ κ → ℝ) (gradV : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (ε_lvl Δ T M_lvl δ : ℝ) : Prop where
  /-- `V₀` has Fréchet/Riesz gradient `gradV x` at every `x ∈ U`. -/
  grad_on : ∀ x ∈ U, HasGradientAt V₀ (gradV x) x
  /-- Nonnegativity of `V₀` on `U`. -/
  nonneg_on : ∀ x ∈ U, 0 ≤ V₀ x
  /-- Nonpositive orbital derivative on `U`. -/
  drift_nonpos_on : ∀ x ∈ U, ⟪gradV x, f x⟫ ≤ 0
  /-- Finite-time flow drop (`\eqref{delta}`) on `{x ∈ U | ε_lvl < V₀ x ∧ V₀ x ≤ M_lvl}`. -/
  flow_drop : ∀ x ∈ U, ε_lvl < V₀ x → V₀ x ≤ M_lvl →
    V₀ (autonomousFlow f x 0 T) ≤ V₀ x - Δ
  /-- `δ`-tube retention in `U` and `Δ / 3` oscillation bound on `{x ∈ U | V₀ x ≤ M_lvl}`. -/
  tube_mem_and_osc : ∀ x ∈ U, V₀ x ≤ M_lvl → ∀ y, ‖y - x‖ ≤ δ →
    y ∈ U ∧ |V₀ x - V₀ y| ≤ Δ / 3
  /-- Strict positivity of the finite-time Lyapunov drop `Δ`. -/
  delta_pos : 0 < Δ
  /-- Strict positivity of the tube radius `δ`. -/
  radius_pos : 0 < δ

/-- Along any segment `[a, b]` on which `φ(s) = autonomousFlow f x₀ t₀ s` stays in `U`,
`s ↦ V₀ (φ s)` is antitone. -/
private lemma antitoneOn_lyapunov_of_mapsTo {κ : Type*} [Fintype κ]
    {f : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {K : ℝ≥0} (hLip : LipschitzWith K f)
    {U : Set (EuclideanSpace ℝ κ)} {V₀ : EuclideanSpace ℝ κ → ℝ}
    {gradV : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    (hgrad : ∀ x ∈ U, HasGradientAt V₀ (gradV x) x)
    (hdrift : ∀ x ∈ U, ⟪gradV x, f x⟫ ≤ 0)
    (x₀ : EuclideanSpace ℝ κ) (t₀ : ℝ) {a b : ℝ}
    (hmem : ∀ s ∈ Icc a b, autonomousFlow f x₀ t₀ s ∈ U) :
    AntitoneOn (fun s ↦ V₀ (autonomousFlow f x₀ t₀ s)) (Icc a b) := by
  let φ := autonomousFlow f x₀ t₀
  have hderiv : ∀ s ∈ Icc a b, HasDerivAt (fun u ↦ V₀ (φ u)) ⟪gradV (φ s), f (φ s)⟫ s := by
    intro s hs
    have hfderiv : HasFDerivAt V₀
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (gradV (φ s))) (φ s) :=
      hasGradientAt_iff_hasFDerivAt.mp (hgrad (φ s) (hmem s hs))
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hfderiv.comp_hasDerivAt s (hasDerivAt_autonomousFlow hLip x₀ t₀ s)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · exact fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  · exact fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs_mem : s ∈ Icc a b := interior_subset hs
    rw [(hderiv s hs_mem).deriv]
    exact hdrift (φ s) (hmem s hs_mem)

private lemma flow_mapsTo_of_collar {κ : Type*} [Fintype κ]
    {f : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {K : ℝ≥0} (hLip : LipschitzWith K f)
    {U : Set (EuclideanSpace ℝ κ)} {V₀ : EuclideanSpace ℝ κ → ℝ}
    {gradV : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {M_lvl δ : ℝ} (hδ : 0 < δ)
    (hgrad : ∀ x ∈ U, HasGradientAt V₀ (gradV x) x)
    (hdrift : ∀ x ∈ U, ⟪gradV x, f x⟫ ≤ 0)
    (hcollar : ∀ x ∈ U, V₀ x ≤ M_lvl → ∀ y, ‖y - x‖ ≤ δ → y ∈ U)
    {x₀ : EuclideanSpace ℝ κ} (hx₀ : x₀ ∈ U) (hV₀ : V₀ x₀ ≤ M_lvl)
    (t₀ : ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    autonomousFlow f x₀ t₀ t ∈ U ∧ V₀ (autonomousFlow f x₀ t₀ t) ≤ V₀ x₀ := by
  let φ := autonomousFlow f x₀ t₀
  have hφ_cont : Continuous φ := continuous_autonomousFlow hLip x₀ t₀
  let S : Set ℝ := {r : ℝ | t₀ ≤ r ∧ ∀ s ∈ Icc t₀ r, φ s ∈ U ∧ V₀ (φ s) ≤ V₀ x₀}
  have ht₀_mem : t₀ ∈ S := ⟨le_rfl, fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1]; simp [φ, hx₀]⟩
  have hstep_right : ∀ r ∈ S, ∃ η > 0, r + η ∈ S := fun r hr ↦ by
    have hrU : φ r ∈ U := (hr.2 r ⟨hr.1, le_rfl⟩).1
    have hrV : V₀ (φ r) ≤ M_lvl := (hr.2 r ⟨hr.1, le_rfl⟩).2.trans hV₀
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := r)) δ hδ
    refine ⟨η / 2, half_pos hη_pos, by linarith [hr.1], ?_⟩
    have hmem_all : ∀ u ∈ Icc t₀ (r + η / 2), φ u ∈ U := fun u hu ↦ by
      rcases le_or_gt u r with hur | hru
      · exact (hr.2 u ⟨hu.1, hur⟩).1
      · have hdist : dist u r < η := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hu.2]
        have hnorm : ‖φ u - φ r‖ ≤ δ := by
          simpa only [dist_eq_norm] using (hη_ball hdist).le
        exact hcollar (φ r) hrU hrV (φ u) hnorm
    have hanti := antitoneOn_lyapunov_of_mapsTo hLip hgrad hdrift x₀ t₀ hmem_all
    intro s hs
    refine ⟨hmem_all s hs, ?_⟩
    have hle := hanti ⟨le_rfl, by linarith [hr.1]⟩ hs hs.1
    simpa only [φ, autonomousFlow_init] using hle
  by_contra hnot
  have hnotS : t ∉ S := fun htS ↦ hnot (htS.2 t ⟨ht, le_rfl⟩)
  have hbdd : BddAbove (S ∩ Icc t₀ t) := ⟨t, fun _ hx ↦ hx.2.2⟩
  have hne : (S ∩ Icc t₀ t).Nonempty := ⟨t₀, ht₀_mem, le_rfl, ht⟩
  let τ : ℝ := sSup (S ∩ Icc t₀ t)
  have hτ_ge : t₀ ≤ τ := le_csSup hbdd ⟨ht₀_mem, le_rfl, ht⟩
  have hτ_le : τ ≤ t := csSup_le hne fun _ hx ↦ hx.2.2
  have hτ_in_S : τ ∈ S := by
    by_cases hτ_eq : τ = t₀
    · rw [hτ_eq]; exact ht₀_mem
    · have hτ_gt : t₀ < τ := lt_of_le_of_ne hτ_ge (Ne.symm hτ_eq)
      obtain ⟨η, hη_pos, hη_ball⟩ :=
        Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := τ)) (δ / 2) (half_pos hδ)
      have hlt_sup : τ - min (η / 2) (τ - t₀) < τ :=
        sub_lt_self τ (lt_min (half_pos hη_pos) (sub_pos.mpr hτ_gt))
      obtain ⟨r, ⟨hrS, hr_bounds⟩, hr_gt⟩ := exists_lt_of_lt_csSup hne hlt_sup
      have hr_le_τ : r ≤ τ := le_csSup hbdd ⟨hrS, hr_bounds⟩
      have hrU : φ r ∈ U := (hrS.2 r ⟨hrS.1, le_rfl⟩).1
      have hrV : V₀ (φ r) ≤ M_lvl := (hrS.2 r ⟨hrS.1, le_rfl⟩).2.trans hV₀
      have hr_dist : dist r τ < η := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        have hmin1 : min (η / 2) (τ - t₀) ≤ η / 2 := min_le_left _ _
        linarith
      have hr_norm : ‖φ r - φ τ‖ ≤ δ / 2 := by
        simpa only [dist_eq_norm] using (hη_ball hr_dist).le
      have hmem_all : ∀ u ∈ Icc t₀ τ, φ u ∈ U := fun u hu ↦ by
        rcases le_or_gt u r with hur | hru
        · exact (hrS.2 u ⟨hu.1, hur⟩).1
        · have hu_dist : dist u τ < η := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]
            have hmin1 : min (η / 2) (τ - t₀) ≤ η / 2 := min_le_left _ _
            linarith
          have hu_norm : ‖φ u - φ τ‖ ≤ δ / 2 := by
            simpa only [dist_eq_norm] using (hη_ball hu_dist).le
          have hur_norm : ‖φ u - φ r‖ ≤ δ := by
            calc
              ‖φ u - φ r‖ = ‖(φ u - φ τ) + (φ τ - φ r)‖ := by abel_nf
              _ ≤ ‖φ u - φ τ‖ + ‖φ τ - φ r‖ := norm_add_le _ _
              _ = ‖φ u - φ τ‖ + ‖φ r - φ τ‖ := by rw [norm_sub_rev (φ τ)]
              _ ≤ δ / 2 + δ / 2 := add_le_add hu_norm hr_norm
              _ = δ := add_halves δ
          exact hcollar (φ r) hrU hrV (φ u) hur_norm
      have hanti := antitoneOn_lyapunov_of_mapsTo hLip hgrad hdrift x₀ t₀ hmem_all
      refine ⟨hτ_ge, fun s hs ↦ ⟨hmem_all s hs, ?_⟩⟩
      have hle := hanti ⟨le_rfl, hτ_ge⟩ hs hs.1
      simpa only [φ, autonomousFlow_init] using hle
  have hτ_lt_t : τ < t := lt_of_le_of_ne hτ_le fun heq ↦ hnotS (heq ▸ hτ_in_S)
  obtain ⟨η, hη_pos, hτ_ext⟩ := hstep_right τ hτ_in_S
  let τ' := min t (τ + η)
  have hτ'_gt : τ < τ' := lt_min hτ_lt_t (by linarith)
  have hτ'_in_S : τ' ∈ S := ⟨hτ_ge.trans hτ'_gt.le,
    fun s hs ↦ hτ_ext.2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩⟩
  exact hτ'_gt.not_ge (le_csSup hbdd ⟨hτ'_in_S, hτ_ge.trans hτ'_gt.le, min_le_left _ _⟩)

/-- Forward basin invariance and sublevel monotonicity of `autonomousFlow` for any
`IsAveragedLyapunov` structure. -/
theorem IsAveragedLyapunov.flow_mem_and_le {κ : Type*} [Fintype κ]
    {f : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {K : ℝ≥0} (hLip : LipschitzWith K f)
    {U : Set (EuclideanSpace ℝ κ)} {V₀ : EuclideanSpace ℝ κ → ℝ}
    {gradV : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {ε_lvl Δ T M_lvl δ : ℝ} (hLyap : IsAveragedLyapunov f U V₀ gradV ε_lvl Δ T M_lvl δ)
    {x₀ : EuclideanSpace ℝ κ} (hx₀ : x₀ ∈ U) (hV₀ : V₀ x₀ ≤ M_lvl)
    (t₀ : ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    autonomousFlow f x₀ t₀ t ∈ U ∧ V₀ (autonomousFlow f x₀ t₀ t) ≤ V₀ x₀ :=
  flow_mapsTo_of_collar hLip hLyap.radius_pos hLyap.grad_on hLyap.drift_nonpos_on
    (fun x hx hV y hy ↦ (hLyap.tube_mem_and_osc x hx hV y hy).1) hx₀ hV₀ t₀ ht

/-- Over any block `[t₀, t₁]` of length `t₁ - t₀ ≥ T` (`T > 0`), for `x₀ ∈ U` with `V₀ x₀ ≤ M_lvl`,
the ODE endpoint `φ(t₁)` stays in `U` and satisfies either `V₀ (φ t₁) ≤ ε_lvl` (when
`V₀ x₀ ≤ ε_lvl`) or `V₀ (φ t₁) ≤ V₀ x₀ - Δ` (when `ε_lvl < V₀ x₀`). -/
theorem IsAveragedLyapunov.flow_drop_or_sublevel {κ : Type*} [Fintype κ]
    {f : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {K : ℝ≥0} (hLip : LipschitzWith K f)
    {U : Set (EuclideanSpace ℝ κ)} {V₀ : EuclideanSpace ℝ κ → ℝ}
    {gradV : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {ε_lvl Δ T M_lvl δ : ℝ} (hLyap : IsAveragedLyapunov f U V₀ gradV ε_lvl Δ T M_lvl δ)
    (hT : 0 < T) {x₀ : EuclideanSpace ℝ κ} (hx₀ : x₀ ∈ U) (hV₀ : V₀ x₀ ≤ M_lvl)
    {t₀ t₁ : ℝ} (ht_len : T ≤ t₁ - t₀) :
    autonomousFlow f x₀ t₀ t₁ ∈ U ∧
      (V₀ (autonomousFlow f x₀ t₀ t₁) ≤ ε_lvl ∨
        V₀ (autonomousFlow f x₀ t₀ t₁) ≤ V₀ x₀ - Δ) := by
  have ht : t₀ ≤ t₁ := by linarith
  have hmem_end := (hLyap.flow_mem_and_le hLip hx₀ hV₀ t₀ ht).1
  refine ⟨hmem_end, ?_⟩
  rcases le_or_gt (V₀ x₀) ε_lvl with hle_eps | hgt_eps
  · exact Or.inl ((hLyap.flow_mem_and_le hLip hx₀ hV₀ t₀ ht).2.trans hle_eps)
  · right
    have htT_ge : t₀ ≤ t₀ + T := by linarith
    have htT_le : t₀ + T ≤ t₁ := by linarith
    obtain ⟨hmem_T, hle_T⟩ := hLyap.flow_mem_and_le hLip hx₀ hV₀ t₀ htT_ge
    have hshift : autonomousFlow f x₀ t₀ t₁ =
        autonomousFlow f (autonomousFlow f x₀ t₀ (t₀ + T)) (t₀ + T) t₁ :=
      (autonomousFlow_shift hLip x₀ t₀ (t₀ + T) t₁).symm
    have hanti_tail : V₀ (autonomousFlow f x₀ t₀ t₁) ≤
        V₀ (autonomousFlow f x₀ t₀ (t₀ + T)) := by
      rw [hshift]
      exact (hLyap.flow_mem_and_le hLip hmem_T (hle_T.trans hV₀) (t₀ + T) htT_le).2
    have htime : autonomousFlow f x₀ t₀ (t₀ + T) = autonomousFlow f x₀ 0 T :=
      autonomousFlow_time_shift hLip x₀ t₀ T
    exact hanti_tail.trans (htime ▸ hLyap.flow_drop x₀ hx₀ hgt_eps hV₀)

/-- Constructor building a local `IsAveragedLyapunov` structure on `U` from strict orbital descent
`⟪gradV x, f x⟫ ≤ -Δ_rate` on `{x ∈ U | ε_lvl / 2 < V₀ x ∧ V₀ x ≤ M_lvl}` (`0 < ε_lvl`) and local
Lipschitz bound `|V₀ x - V₀ y| ≤ L_V * ‖y - x‖` on the `δ`-tube around `{x ∈ U | V₀ x ≤ M_lvl}`,
yielding finite-time drop `Δ := min (ε_lvl / 2) (Δ_rate * T) > 0` at horizon `T > 0`. -/
theorem IsAveragedLyapunov.of_strict_descent_on {κ : Type*} [Fintype κ]
    {f : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {K : ℝ≥0} (hLip : LipschitzWith K f)
    {U : Set (EuclideanSpace ℝ κ)} {V₀ : EuclideanSpace ℝ κ → ℝ}
    {gradV : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {ε_lvl Δ_rate T M_lvl δ L_V : ℝ}
    (hgrad : ∀ x ∈ U, HasGradientAt V₀ (gradV x) x)
    (hnonneg : ∀ x ∈ U, 0 ≤ V₀ x)
    (hdrift : ∀ x ∈ U, ⟪gradV x, f x⟫ ≤ 0)
    (hstrict : ∀ x ∈ U, ε_lvl / 2 < V₀ x → V₀ x ≤ M_lvl → ⟪gradV x, f x⟫ ≤ -Δ_rate)
    (htube : ∀ x ∈ U, V₀ x ≤ M_lvl → ∀ y, ‖y - x‖ ≤ δ →
      y ∈ U ∧ |V₀ x - V₀ y| ≤ L_V * ‖y - x‖)
    (hε : 0 < ε_lvl) (hΔ : 0 < Δ_rate) (hT : 0 < T) (hδ : 0 < δ) (hLV_nn : 0 ≤ L_V)
    (hδ_small : L_V * δ ≤ min (ε_lvl / 2) (Δ_rate * T) / 3) :
    IsAveragedLyapunov f U V₀ gradV ε_lvl (min (ε_lvl / 2) (Δ_rate * T)) T M_lvl δ where
  grad_on := hgrad
  nonneg_on := hnonneg
  drift_nonpos_on := hdrift
  flow_drop x hx hgt hle := by
    let φ := autonomousFlow f x 0
    have hmaps : ∀ s ∈ Icc (0 : ℝ) T, φ s ∈ U ∧ V₀ (φ s) ≤ V₀ x :=
      fun s hs ↦ flow_mapsTo_of_collar hLip hδ hgrad hdrift
        (fun z hz hVz y hy ↦ (htube z hz hVz y hy).1) hx hle 0 hs.1
    have hanti := antitoneOn_lyapunov_of_mapsTo hLip hgrad hdrift x 0
      (fun s hs ↦ (hmaps s hs).1)
    by_cases hex : ∃ s ∈ Icc (0 : ℝ) T, V₀ (φ s) ≤ V₀ x - min (ε_lvl / 2) (Δ_rate * T)
    · obtain ⟨s, hs, hVs⟩ := hex
      exact (hanti hs ⟨hT.le, le_rfl⟩ hs.2).trans hVs
    · push Not at hex
      let ψ : ℝ → ℝ := fun s ↦ V₀ (φ s) + Δ_rate * s
      have hψ_deriv : ∀ s ∈ Icc (0 : ℝ) T,
          HasDerivAt ψ (⟪gradV (φ s), f (φ s)⟫ + Δ_rate) s := by
        intro s hs
        have hfderiv : HasFDerivAt V₀
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (gradV (φ s))) (φ s) :=
          hasGradientAt_iff_hasFDerivAt.mp (hgrad (φ s) (hmaps s hs).1)
        have h1 : HasDerivAt (fun u ↦ V₀ (φ u)) ⟪gradV (φ s), f (φ s)⟫ s := by
          simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
            hfderiv.comp_hasDerivAt s (hasDerivAt_autonomousFlow hLip x 0 s)
        have hlin : HasDerivAt (fun u ↦ Δ_rate * u) Δ_rate s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul Δ_rate
        exact h1.add hlin
      have hψ_anti : AntitoneOn ψ (Icc (0 : ℝ) T) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
        · exact fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt
        · exact fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs_mem : s ∈ Icc (0 : ℝ) T := interior_subset hs
          rw [(hψ_deriv s hs_mem).deriv]
          have hgt_half : ε_lvl / 2 < V₀ (φ s) := by
            have h1 := hex s hs_mem
            have h2 : min (ε_lvl / 2) (Δ_rate * T) ≤ ε_lvl / 2 := min_le_left _ _
            linarith
          have hle_M : V₀ (φ s) ≤ M_lvl := (hmaps s hs_mem).2.trans hle
          linarith [hstrict (φ s) (hmaps s hs_mem).1 hgt_half hle_M]
      have hle_T := hψ_anti ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
      dsimp [ψ, φ] at hle_T
      rw [autonomousFlow_init, mul_zero, add_zero] at hle_T
      have hmin_r : min (ε_lvl / 2) (Δ_rate * T) ≤ Δ_rate * T := min_le_right _ _
      linarith
  tube_mem_and_osc x hx hle y hy :=
    ⟨(htube x hx hle y hy).1,
      (htube x hx hle y hy).2.trans ((mul_le_mul_of_nonneg_left hy hLV_nn).trans hδ_small)⟩
  delta_pos := lt_min (half_pos hε) (mul_pos hΔ hT)
  radius_pos := hδ

/-- Repaired finite-time trapping horizon: if each block has duration
`T_k + T ≤ T_{k+1} ≤ T_k + T_max` and tracking error `≤ δ`, then each block outside
`{V₀ ≤ ε_lvl + 2 * Δ / 3}` decreases `V₀(x̄(n_k))` by at least `Δ - Δ / 3 = 2 * Δ / 3`, so within
`K_trap = Nat.floor (3 * max 0 (supV - ε_lvl) / (2 * Δ)) + 1` blocks (spanning time
`≤ K_trap * T_max`), the consensus state enters `{x ∈ U | V₀ x ≤ ε_lvl + 2 * Δ / 3}` and remains
there for all subsequent blocks (`Allerton-paper.tex`, lines 303–315). -/
def repairedTrappingTime (supV ε_lvl Δ T_max : ℝ) : ℝ :=
  ((Nat.floor (3 * max 0 (supV - ε_lvl) / (2 * Δ)) + 1 : ℕ) : ℝ) * T_max

theorem repairedTrappingTime_def (supV ε_lvl Δ T_max : ℝ) :
    repairedTrappingTime supV ε_lvl Δ T_max =
      ((Nat.floor (3 * max 0 (supV - ε_lvl) / (2 * Δ)) + 1 : ℕ) : ℝ) * T_max := rfl

theorem repairedTrappingTime_nonneg {supV ε_lvl Δ T_max : ℝ} (hTmax : 0 ≤ T_max) :
    0 ≤ repairedTrappingTime supV ε_lvl Δ T_max := by
  rw [repairedTrappingTime_def]; positivity

/-- **Deterministic Local Krasovskii Trapping Theorem** (`Allerton-paper.tex`, lines 303–319):
suppose `V₀` is a local `IsAveragedLyapunov` function on `U` with ceiling
`M_lvl := max supV (ε_lvl + 2 * Δ / 3)`, each block `[n_k, n_{k+1}]` satisfies
`T ≤ T_{k+1} - T_k ≤ T_max`, the initial consensus state satisfies `x̄(n₀) ∈ U` and
`V₀ (x̄(n₀)) ≤ supV`, and for every block `k ≥ 0` the block tracking error
`blockTrackingError ≤ δ`. Then:
1. **Basin & sublevel invariance**: for every block `k : ℕ`, `x̄(n_k) ∈ U` and
   `V₀ (x̄(n_k)) ≤ max supV (ε_lvl + 2 * Δ / 3)`.
2. **Finite-time trapping in `N^{(δ)}(A^{ε + 2Δ/3})`**: for every
   `t ≥ stepClock a n₀ + repairedTrappingTime supV ε_lvl Δ T_max`, there exists a consensus vector
   `y ∈ U` with `V₀ y ≤ ε_lvl + 2 * Δ / 3` such that
   `matHNorm H (interpolatedPath a X t - replicateRow ι y) ≤ δ`. -/
theorem consensus_in_sublevel_and_trapping_of_forall_tracking_lt
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ i x y, ‖h i x - h i y‖ ≤ L * ‖x - y‖)
    {U : Set (EuclideanSpace ℝ κ)}
    {V₀ : EuclideanSpace ℝ κ → ℝ} {gradV : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {ε_lvl Δ T T_max supV δ : ℝ}
    (hLyap : IsAveragedLyapunov (averagedDrift (stationaryDist hStoch hPrim) h)
      U V₀ gradV ε_lvl Δ T (max supV (ε_lvl + 2 * Δ / 3)) δ)
    {X : ℕ → Matrix ι κ ℝ}
    (hT : 0 < T) (_hTmax : T ≤ T_max)
    {n₀ : ℕ}
    (hclock_upper : ∀ k : ℕ,
      blockTime a T n₀ (k + 1) - blockTime a T n₀ k ≤ T_max)
    (hinit_U : WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n₀) ∈ U)
    (hinit_V : V₀ (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X n₀)) ≤ supV)
    (htrack : ∀ k : ℕ,
      blockTrackingError hStoch hPrim a h X
        (blockIndex a T n₀ k) (blockIndex a T n₀ (k + 1)) ≤ δ) :
    (∀ k : ℕ,
      WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X (blockIndex a T n₀ k)) ∈ U ∧
      V₀ (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X (blockIndex a T n₀ k))) ≤
        max supV (ε_lvl + 2 * Δ / 3)) ∧
    (∀ t ≥ stepClock a n₀ + repairedTrappingTime supV ε_lvl Δ T_max,
      ∃ y ∈ U, V₀ y ≤ ε_lvl + 2 * Δ / 3 ∧
        matHNorm (lyapunovH hStoch hPrim) (interpolatedPath a X t - replicateRow ι y) ≤ δ) := by
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ (ha_pos n).le
  have hLip_avg := lipschitzWith_averagedDrift (isProbDist_stationaryDist hStoch hPrim) hL hLip
  let f_avg := averagedDrift (stationaryDist hStoch hPrim) h
  let M_lvl := max supV (ε_lvl + 2 * Δ / 3)
  let xBar (k : ℕ) : EuclideanSpace ℝ κ :=
    WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* X (blockIndex a T n₀ k))
  let tk (k : ℕ) : ℝ := blockTime a T n₀ k
  have htk_eq : ∀ k, tk k = stepClock a (blockIndex a T n₀ k) := fun _ ↦ rfl
  have htk_lower : ∀ k : ℕ, T ≤ tk (k + 1) - tk k :=
    fun k ↦ (blockTime_sub_bounds ha_nn ha_div hT n₀ k).1
  have htk_le : ∀ k : ℕ, tk k ≤ tk (k + 1) := fun k ↦ by linarith [htk_lower k]
  have hΔ_pos : 0 < Δ := hLyap.delta_pos
  -- Distance between `xBar (k + 1)` and the ODE endpoint at `tk (k + 1)`:
  have hxBar_step : ∀ k : ℕ,
      ‖xBar (k + 1) - autonomousFlow f_avg (xBar k) (tk k) (tk (k + 1))‖ ≤ δ := fun k ↦ by
    let φ_end := autonomousFlow f_avg (xBar k) (tk k) (tk (k + 1))
    have hpt := matHNorm_interpolatedPath_sub_blockODETraj_le hStoch hPrim ha_pos ha_div
      hL hLip X (n₀ := blockIndex a T n₀ k) (n₁ := blockIndex a T n₀ (k + 1))
      (t := tk (k + 1)) ⟨htk_le k, le_rfl⟩
    rw [htk_eq (k + 1), interpolatedPath_stepClock ha_pos] at hpt
    have hode_eq : blockODETraj hStoch hPrim h
        (X (blockIndex a T n₀ k)) (tk k) (tk (k + 1)) = replicateRow ι φ_end := rfl
    have hvec_eq : WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ*
        (X (blockIndex a T n₀ (k + 1)) -
          blockODETraj hStoch hPrim h (X (blockIndex a T n₀ k)) (tk k) (tk (k + 1)))) =
        xBar (k + 1) - φ_end := by
      rw [hode_eq]
      ext j
      have hprob := isProbDist_stationaryDist hStoch hPrim
      simp only [PiLp.sub_apply, vecMul, dotProduct, Matrix.sub_apply,
        mul_sub, Finset.sum_sub_distrib, replicateRow_apply]
      have hsum1 : ∑ i : ι, stationaryDist hStoch hPrim i * φ_end j = φ_end j := by
        rw [← Finset.sum_mul, hprob.sum_eq_one, one_mul]
      rw [hsum1]; rfl
    rw [← hvec_eq]
    exact (norm_toLp_stationary_vecMul_le_matHNorm hStoch hPrim _).trans
      (hpt.trans (htrack k))
  -- One-block step lemma: if `xBar k ∈ U` and `V₀ (xBar k) ≤ M_lvl`, then `xBar (k + 1) ∈ U` and
  -- either `V₀ (xBar (k + 1)) ≤ ε_lvl + Δ / 3` or `V₀ (xBar (k + 1)) ≤ V₀ (xBar k) - 2 * Δ / 3`.
  have hV_step : ∀ k : ℕ, xBar k ∈ U → V₀ (xBar k) ≤ M_lvl →
      xBar (k + 1) ∈ U ∧
        (V₀ (xBar (k + 1)) ≤ ε_lvl + Δ / 3 ∨
          V₀ (xBar (k + 1)) ≤ V₀ (xBar k) - 2 * Δ / 3) := fun k hxU hxV ↦ by
    let φ_end := autonomousFlow f_avg (xBar k) (tk k) (tk (k + 1))
    obtain ⟨hφ_U, hφ_V_cases⟩ := hLyap.flow_drop_or_sublevel hLip_avg hT hxU hxV (htk_lower k)
    have hφ_le_M : V₀ φ_end ≤ M_lvl :=
      (hLyap.flow_mem_and_le hLip_avg hxU hxV (tk k) (htk_le k)).2.trans hxV
    obtain ⟨hx_next_U, hosc⟩ := hLyap.tube_mem_and_osc φ_end hφ_U hφ_le_M (xBar (k + 1))
      (hxBar_step k)
    have hpert : V₀ (xBar (k + 1)) ≤ V₀ φ_end + Δ / 3 := by
      have h1 := (abs_le.mp hosc).1
      linarith
    refine ⟨hx_next_U, ?_⟩
    rcases hφ_V_cases with hsub | hdrop
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  -- Part 1: Induction over all `k : ℕ` for `xBar k ∈ U ∧ V₀ (xBar k) ≤ M_lvl`.
  have hinv_all : ∀ k : ℕ, xBar k ∈ U ∧ V₀ (xBar k) ≤ M_lvl := by
    intro k
    induction k with
    | zero =>
      exact ⟨hinit_U, hinit_V.trans (le_max_left _ _)⟩
    | succ k ih =>
      obtain ⟨hx_next_U, hcases⟩ := hV_step k ih.1 ih.2
      refine ⟨hx_next_U, ?_⟩
      rcases hcases with h1 | h2
      · exact (by linarith : V₀ (xBar (k + 1)) ≤ ε_lvl + 2 * Δ / 3).trans (le_max_right _ _)
      · have := ih.2; linarith
  -- Forward invariance of `{V₀ ≤ ε_lvl + 2 * Δ / 3}`:
  have htrap_forward : ∀ k₀ k : ℕ, V₀ (xBar k₀) ≤ ε_lvl + 2 * Δ / 3 → k₀ ≤ k →
      V₀ (xBar k) ≤ ε_lvl + 2 * Δ / 3 := by
    intro k₀ k hk₀ hle
    induction hle with
    | refl => exact hk₀
    | @step m _ ih =>
      obtain ⟨_, hcases⟩ := hV_step m (hinv_all m).1 (hinv_all m).2
      rcases hcases with h1 | h2 <;> linarith
  -- Finite hitting index `K_trap = Nat.floor (3 * max 0 (supV - ε_lvl) / (2 * Δ)) + 1`:
  let K_trap : ℕ := Nat.floor (3 * max 0 (supV - ε_lvl) / (2 * Δ)) + 1
  have hhit : ∃ k₀ ≤ K_trap, V₀ (xBar k₀) ≤ ε_lvl + 2 * Δ / 3 := by
    by_contra! hno
    have hdec_iter : ∀ k ≤ K_trap,
        V₀ (xBar k) ≤ supV - (k : ℝ) * (2 * Δ / 3) := by
      intro k hk
      induction k with
      | zero =>
        simp only [CharP.cast_eq_zero, zero_mul, sub_zero]
        exact hinit_V
      | succ k ih =>
        obtain ⟨_, hcases⟩ := hV_step k (hinv_all k).1 (hinv_all k).2
        rcases hcases with h1 | h2
        · exfalso
          exact (hno (k + 1) hk).not_ge (by linarith)
        · have prev := ih (by omega)
          push_cast; linarith
    have hK_val := hdec_iter K_trap le_rfl
    have hV_gt_eps : ε_lvl < V₀ (xBar K_trap) := by
      have := hno K_trap le_rfl; linarith
    have hK_gt : 3 * max 0 (supV - ε_lvl) / (2 * Δ) < (K_trap : ℝ) := by
      dsimp [K_trap]; push_cast; exact Nat.lt_floor_add_one _
    have h2Δ_pos : 0 < 2 * Δ := by linarith
    have hmul_gt : max 0 (supV - ε_lvl) < (K_trap : ℝ) * (2 * Δ / 3) := by
      have h1 := (div_lt_iff₀ h2Δ_pos).mp hK_gt; linarith
    have hge_diff : supV - ε_lvl ≤ max 0 (supV - ε_lvl) := le_max_right _ _
    linarith
  obtain ⟨k₀, hk₀_le, hk₀_sub⟩ := hhit
  have htrap_from_K : ∀ k ≥ K_trap, V₀ (xBar k) ≤ ε_lvl + 2 * Δ / 3 :=
    fun k hk ↦ htrap_forward k₀ k hk₀_sub (hk₀_le.trans hk)
  have htk_K_le : tk K_trap ≤ stepClock a n₀ + repairedTrappingTime supV ε_lvl Δ T_max := by
    have htele_ub : ∀ k : ℕ, tk k ≤ stepClock a n₀ + (k : ℝ) * T_max := by
      intro k
      induction k with
      | zero => rw [htk_eq 0, blockIndex_zero]; simp
      | succ k ih =>
        have hub := hclock_upper k
        dsimp [tk] at ih ⊢; push_cast; linarith
    simpa [repairedTrappingTime_def, K_trap] using htele_ub K_trap
  refine ⟨hinv_all, fun t ht ↦ ?_⟩
  have ht_ge_K : tk K_trap ≤ t := htk_K_le.trans ht
  have hex_block : ∃ k ≥ K_trap, t ∈ Icc (tk k) (tk (k + 1)) := by
    classical
    have htk_unbdd : ∃ m : ℕ, t < tk (m + 1) := by
      let m : ℕ := Nat.ceil ((t - stepClock a n₀) / T) + 1
      refine ⟨m, ?_⟩
      have htele_lb : ∀ r : ℕ, stepClock a n₀ + (r : ℝ) * T ≤ tk r := by
        intro r
        induction r with
        | zero => rw [htk_eq 0, blockIndex_zero]; simp
        | succ r ihr =>
          have hlb := htk_lower r; push_cast; linarith
      have hceil : (t - stepClock a n₀) / T ≤ Nat.ceil ((t - stepClock a n₀) / T) := Nat.le_ceil _
      have h1 : t - stepClock a n₀ ≤ (Nat.ceil ((t - stepClock a n₀) / T) : ℝ) * T :=
        (div_le_iff₀ hT).mp hceil
      have h2 := htele_lb (m + 1)
      dsimp [m] at h2; push_cast at h2; linarith
    set k := Nat.find htk_unbdd with hk_def
    have hk_spec : t < tk (k + 1) := Nat.find_spec htk_unbdd
    have hk_ge_K : K_trap ≤ k := by
      by_contra! hlt_K
      have hmono_tk : Monotone tk := monotone_nat_of_le_succ htk_le
      have hle := hmono_tk (Nat.succ_le_of_lt hlt_K)
      linarith
    have ht_ge_k : tk k ≤ t := by
      rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hk_pos
      · have h0K : K_trap = 0 := by omega
        rw [← hk0, ← h0K]; exact ht_ge_K
      · have hlt_sub : k - 1 < Nat.find htk_unbdd := hk_def ▸ Nat.sub_lt hk_pos zero_lt_one
        have hmin : ¬ t < tk (k - 1 + 1) := Nat.find_min htk_unbdd hlt_sub
        rw [Nat.sub_add_cancel hk_pos] at hmin
        exact not_lt.mp hmin
    exact ⟨k, hk_ge_K, ht_ge_k, hk_spec.le⟩
  obtain ⟨k, hk_ge_K, htk_mem⟩ := hex_block
  let y := autonomousFlow f_avg (xBar k) (tk k) t
  obtain ⟨hyU, hyV_le⟩ := hLyap.flow_mem_and_le hLip_avg (hinv_all k).1 (hinv_all k).2
    (tk k) htk_mem.1
  refine ⟨y, hyU, hyV_le.trans (htrap_from_K k hk_ge_K), ?_⟩
  have hpt := matHNorm_interpolatedPath_sub_blockODETraj_le hStoch hPrim ha_pos ha_div
    hL hLip X (n₀ := blockIndex a T n₀ k) (n₁ := blockIndex a T n₀ (k + 1)) htk_mem
  exact hpt.trans (htrack k)

end LyapunovTrapping

end Papers.arxiv_2210_04253
end
