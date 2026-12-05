/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, Balázs Boros, Josef Hofbauer,
   "The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation",
   arXiv:2210.06119, https://arxiv.org/abs/2210.06119, DOI:
   https://doi.org/10.1016/j.aml.2023.108671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06119.EquilibriumAndStability
public import Papers.arxiv_2210_06119.LocalCenterGraphZero

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.LocalExtr
import TauCeti.Analysis.Analytic.Inverse

/-!
# Global Real-Analytic Two-Dimensional Center Manifold `\mathcal{M}`

Construction of the global invariant surface `\mathcal{C}` in `(p, q, r)` coordinates, proof
that `\mathcal{C}` is a two-dimensional real-analytic submanifold
(`TauCeti.IsAnalyticSubmanifold 2`) via local graph straightening at `0` (`LocalCenterGraphZero`)
and the analytic inverse function theorem away from `0`, diffeomorphic transport
`\mathcal{M} = \Psi^{-1}(\mathcal{C})` into the positive orthant `posOrthant3`, and periodic-orbit
foliation for Murad Banaji, Balázs Boros, and Josef Hofbauer, *The smallest bimolecular
mass-action system with a vertical Andronov--Hopf bifurcation* (`arXiv:2210.06119`), formalized in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_06119.transformedCenterSurface`: global invariant surface
  `\mathcal{C} = \{0\} \cup \{\gamma_q(t) \mid q > 0,\, t \in \mathbb{R}\}`.
- `Papers.arxiv_2210_06119.isAnalyticSubmanifold_transformedCenterSurface`: global
  two-dimensional real-analyticity of `transformedCenterSurface κ`.
- `Papers.arxiv_2210_06119.centerManifold`: global invariant surface
  `\mathcal{M} = \Psi^{-1}(\mathcal{C})` in original coordinates.
- `Papers.arxiv_2210_06119.origPeriodicOrbit`: periodic orbits `\Psi^{-1} \circ \gamma_q`
  foliating `centerManifold κ`.
- `Papers.arxiv_2210_06119.centerManifold_subset_posOrthant3`: inclusion `\mathcal{M} \subseteq
  \mathbb{R}^3_+`.
- `Papers.arxiv_2210_06119.isAnalyticSubmanifold_centerManifold`: two-dimensional
  real-analytic submanifold structure on `centerManifold κ`.
- `Papers.arxiv_2210_06119.centerManifold_invariant_and_periodic`: forward invariance and
  periodic-orbit decomposition of `centerManifold κ`.

## Source correspondence

- `sections/3_analysis.tex`:
  - Theorem 1(iii) (`lines 34, 113–115`):
    `transformedCenterSurface`, `isAnalyticSubmanifold_transformedCenterSurface`, `centerManifold`,
    `origPeriodicOrbit`, `centerManifold_subset_posOrthant3`,
    `isAnalyticSubmanifold_centerManifold`, `centerManifold_invariant_and_periodic`.
-/

public section

open Filter Function Metric ODE Set
open scoped Topology

namespace Papers.arxiv_2210_06119

/-! ## 1. Equilibrium Coordinate Identification and Global Surface `\mathcal{C}` -/

/-- Under positive rates and `κ 0 = κ 1 + κ 2`, `\Psi^{-1}(0) = posEquilibrium κ`. -/
@[simp] theorem coordPsiInv_zero_eq_posEquilibrium {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) :
    coordPsiInv κ 0 = posEquilibrium κ := by
  have h0 : hopfAlpha κ / κ 0 * Real.exp (-0) = posEquilibrium κ 0 := by
    rw [neg_zero, Real.exp_zero, mul_one, hopfAlpha_div_zero_eq_sqrt hκ,
      posEquilibrium_apply_zero]
  have h1 : hopfAlpha κ / κ 2 * Real.exp (0 + 0) = posEquilibrium κ 1 := by
    rw [add_zero, Real.exp_zero, mul_one, hopfAlpha_div_two_eq_sqrt hκ,
      posEquilibrium_apply_one]
  have hbal := posEquilibrium_zero_sub_one_add_two_of_eq hκ hcrit
  ext i; fin_cases i
  · simpa [coordPsiInv_apply_zero] using h0
  · simpa [coordPsiInv_apply_one] using h1
  · simp only [Fin.reduceFinMk, coordPsiInv_apply_two, Pi.zero_apply]
    rw [h0, h1]; linarith

/-- Under positive rates and `κ 0 = κ 1 + κ 2`, `\Psi(posEquilibrium κ) = 0`. -/
@[simp] theorem coordPsi_posEquilibrium_eq_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) :
    coordPsi κ (posEquilibrium κ) = 0 := by
  rw [← coordPsiInv_zero_eq_posEquilibrium hκ hcrit, coordPsi_coordPsiInv hκ]

/-- The global invariant center surface
`\mathcal{C} = \{0\} \cup \{\Phi^t(0, q, h(q)) \mid q > 0,\, t \in \mathbb{R}\}`
in `(p, q, r)` coordinates. -/
@[expose] def transformedCenterSurface (κ : Fin 4 → ℝ) : Set (Fin 3 → ℝ) :=
  insert (0 : Fin 3 → ℝ) {w | ∃ q : ℝ, 0 < q ∧ ∃ t : ℝ, w = periodicOrbit3D κ q t}

theorem transformedCenterSurface_def (κ : Fin 4 → ℝ) :
    transformedCenterSurface κ =
      insert (0 : Fin 3 → ℝ) {w | ∃ q : ℝ, 0 < q ∧ ∃ t : ℝ, w = periodicOrbit3D κ q t} := rfl

@[simp] theorem mem_transformedCenterSurface_iff {κ : Fin 4 → ℝ} {w : Fin 3 → ℝ} :
    w ∈ transformedCenterSurface κ ↔
      w = 0 ∨ ∃ q : ℝ, 0 < q ∧ ∃ t : ℝ, w = periodicOrbit3D κ q t := Iff.rfl

/-- `0` lies in `transformedCenterSurface κ`. -/
theorem zero_mem_transformedCenterSurface (κ : Fin 4 → ℝ) :
    (0 : Fin 3 → ℝ) ∈ transformedCenterSurface κ :=
  Or.inl rfl

/-- Every point on `periodicOrbit3D κ q` (`0 < q`) lies in `transformedCenterSurface κ`. -/
theorem periodicOrbit3D_mem_transformedCenterSurface {κ : Fin 4 → ℝ} {q : ℝ} (hq : 0 < q)
    (t : ℝ) : periodicOrbit3D κ q t ∈ transformedCenterSurface κ :=
  Or.inr ⟨q, hq, t, rfl⟩

/-- `0 : Fin 3 → ℝ` is fixed under `transformedSemiflow κ` for `0 ≤ t`. -/
@[simp] theorem transformedSemiflow_zero_state {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {t : ℝ} (ht : 0 ≤ t) : transformedSemiflow κ t 0 = 0 := by
  have hconst : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun _ : ℝ ↦ (0 : Fin 3 → ℝ)) (transformedField κ 0) (Ici 0) s := by
    intro s _
    have hf0 : transformedField κ 0 = 0 := by
      ext i; fin_cases i <;> simp
    rw [hf0]
    exact hasDerivWithinAt_const s (Ici 0) 0
  exact (eqOn_Ici_transformedSemiflow hκ rfl hconst ht).symm

/-- `periodicOrbit3D κ q (t + s) = transformedSemiflow κ t (periodicOrbit3D κ q s)` for `t ≥ 0`
and `q > 0`. -/
theorem periodicOrbit3D_add_eq_transformedSemiflow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    periodicOrbit3D κ q (t + s) = transformedSemiflow κ t (periodicOrbit3D κ q s) := by
  let δ : ℝ → Fin 3 → ℝ := fun u ↦ periodicOrbit3D κ q (u + s)
  have hδ : ∀ u ∈ Ici (0 : ℝ),
      HasDerivWithinAt δ (transformedField κ (δ u)) (Ici 0) u := fun u _ ↦ by
    have hd := (hasDerivAt_periodicOrbit3D hκ hq (u + s)).scomp u ((hasDerivAt_id u).add_const s)
    simpa [δ, Function.comp_def] using hd.hasDerivWithinAt
  exact eqOn_Ici_transformedSemiflow hκ (by simp [δ]) hδ ht

/-- Forward invariance of `transformedCenterSurface κ` under `transformedSemiflow κ`. -/
theorem transformedSemiflow_mem_transformedCenterSurface {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {w : Fin 3 → ℝ} (hw : w ∈ transformedCenterSurface κ) {t : ℝ} (ht : 0 ≤ t) :
    transformedSemiflow κ t w ∈ transformedCenterSurface κ := by
  rcases hw with rfl | ⟨q, hq, s, rfl⟩
  · rw [transformedSemiflow_zero_state hκ ht]
    exact zero_mem_transformedCenterSurface κ
  · rw [← periodicOrbit3D_add_eq_transformedSemiflow hκ hq ht s]
    exact periodicOrbit3D_mem_transformedCenterSurface hq (t + s)

/-! ## 2. Two-Dimensional Real-Analyticity of `transformedCenterSurface κ` -/

private lemma norm_cons_zero_eq {a : ℝ} (ha : 0 < a) :
    ‖(![a, 0] : Fin 2 → ℝ)‖ = a := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ha.le).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp [abs_of_pos ha, ha.le]
  · calc a = ‖(![a, 0] : Fin 2 → ℝ) 0‖ := by simp [abs_of_pos ha]
      _ ≤ ‖(![a, 0] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 0

private lemma exists_hamiltonianH_sublevel_subset_ball {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {r : ℝ} (hr : 0 < r) :
    ∃ L > 0, ∀ v : Fin 2 → ℝ, hamiltonianH κ v < L → v ∈ Metric.ball 0 r := by
  have h3 := hκ 3
  have hsph_ne : (Metric.sphere (0 : Fin 2 → ℝ) (r / 2)).Nonempty := by
    refine ⟨![r / 2, 0], ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_cons_zero_eq (half_pos hr)]
  obtain ⟨pq_min, hpq_min_sph, hpq_min_le⟩ :=
    (isCompact_sphere (0 : Fin 2 → ℝ) (r / 2)).exists_isMinOn hsph_ne
      (continuous_hamiltonianH κ).continuousOn
  have hL_sph : 0 < hamiltonianH κ pq_min := by
    have hne0 : pq_min ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_zero_right, norm_zero] at hpq_min_sph
      linarith [half_pos hr]
    exact lt_of_le_of_ne (hamiltonianH_nonneg hκ pq_min)
      (Ne.symm (mt (hamiltonianH_eq_zero_iff hκ).mp hne0))
  refine ⟨hamiltonianH κ pq_min, hL_sph, fun u hu ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  by_contra hge; push Not at hge
  have ht_le : r / 2 ≤ ‖u‖ := by linarith [half_pos hr]
  have hu_pos : 0 < ‖u‖ := by linarith [half_pos hr]
  let s : ℝ := (r / 2) / ‖u‖
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hu_pos).mpr ht_le
  let u_s : Fin 2 → ℝ := s • u
  have hu_s_sph : u_s ∈ Metric.sphere (0 : Fin 2 → ℝ) (r / 2) := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0]
    dsimp [s]; exact div_mul_cancel₀ _ hu_pos.ne'
  have hH_mono : hamiltonianH κ u_s ≤ hamiltonianH κ u := by
    simp only [hamiltonianH_def, u_s, Pi.smul_apply, smul_eq_mul]
    have hp_le : κ 1 / 2 * (s * u 0) ^ 2 ≤ κ 1 / 2 * u 0 ^ 2 := by
      have hsq : (s * u 0) ^ 2 ≤ u 0 ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg (u 0)) (pow_le_one₀ hs0 hs1)
      exact mul_le_mul_of_nonneg_left hsq (div_nonneg (hκ 1).le zero_le_two)
    have hq_le : potentialQ κ (s * u 1) ≤ potentialQ κ (u 1) := by
      rcases le_or_gt 0 (u 1) with hq | hq
      · exact (strictMonoOn_potentialQ_Ici h3).monotoneOn
          (mul_nonneg hs0 hq) hq (mul_le_of_le_one_left hq hs1)
      · exact (strictAntiOn_potentialQ_Iic h3).antitoneOn
          hq.le (mul_nonpos_of_nonneg_of_nonpos hs0 hq.le)
          (by
            have hsub : (1 - s) * u 1 ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1) hq.le
            linarith)
    linarith
  exact not_lt_of_ge (hpq_min_le hu_s_sph) (lt_of_le_of_lt hH_mono hu)

private lemma isAnalyticSubmanifold_transformedCenterSurface_near_zero {κ : Fin 4 → ℝ}
    (hκ : ∀ i, 0 < κ i) :
    ∃ U : Set (Fin 3 → ℝ), IsOpen U ∧ (0 : Fin 3 → ℝ) ∈ U ∧
      TauCeti.IsAnalyticSubmanifold 2 (transformedCenterSurface κ ∩ U) := by
  obtain ⟨δ_in, δ_out, g₀, hδ_in, hδ_le, hg₀_an, hg₀_zero, hg₀_eq_h, hg₀_inv, hg₀_back⟩ :=
    exists_local_center_graph_zero hκ
  obtain ⟨L_tiny, hL_tiny, hsub_tiny⟩ := exists_hamiltonianH_sublevel_subset_ball hκ hδ_in
  let W : Set (Fin 2 → ℝ) := {v | hamiltonianH κ v < L_tiny}
  have hW_open : IsOpen W := isOpen_Iio.preimage (continuous_hamiltonianH κ)
  have hW_sub : W ⊆ Metric.ball 0 δ_in := fun v hv ↦ hsub_tiny v hv
  have hW_an : AnalyticOnNhd ℝ g₀ W :=
    hg₀_an.mono (hW_sub.trans (Metric.ball_subset_ball hδ_le))
  let U : Set (Fin 3 → ℝ) := {w | ![w 0, w 1] ∈ W}
  have hproj_cont : Continuous (fun w : Fin 3 → ℝ ↦ (![w 0, w 1] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_apply 0; exact continuous_apply 1]
  have hU_open : IsOpen U := hW_open.preimage hproj_cont
  have h0U : (0 : Fin 3 → ℝ) ∈ U := by
    change hamiltonianH κ ![0, 0] < L_tiny
    have hv0 : (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    rwa [hv0, hamiltonianH_zero]
  have hset_eq : transformedCenterSurface κ ∩ U =
      {w : Fin 3 → ℝ | ![w 0, w 1] ∈ W ∧ w 2 = g₀ ![w 0, w 1]} := by
    ext w
    simp only [mem_inter_iff, mem_transformedCenterSurface_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨rfl | ⟨q, hq, s, rfl⟩, hwU⟩
      · refine ⟨hwU, ?_⟩
        have hv0 : (![(0 : Fin 3 → ℝ) 0, (0 : Fin 3 → ℝ) 1] : Fin 2 → ℝ) = 0 := by
          ext i; fin_cases i <;> rfl
        rw [hv0, hg₀_zero]; rfl
      · refine ⟨hwU, ?_⟩
        have hproj : ![periodicOrbit3D κ q s 0, periodicOrbit3D κ q s 1] =
            planarFlow κ s ![0, q] := periodicOrbit3D_proj_planarFlow hκ hq s
        have hH_q : hamiltonianH κ ![0, q] < L_tiny := by
          change hamiltonianH κ ![periodicOrbit3D κ q s 0, periodicOrbit3D κ q s 1] < L_tiny at hwU
          rwa [hproj, hamiltonianH_planarFlow] at hwU
        have hq_ball : (![0, q] : Fin 2 → ℝ) ∈ Metric.ball 0 δ_in := hW_sub hH_q
        have hq_lt_out : q < δ_out := by
          have hb := hq_ball
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ_in] at hb
          have h1 : |q| < δ_in := by simpa using hb 1
          rw [abs_of_pos hq] at h1
          exact h1.trans_le hδ_le
        let r : ℝ := s - ⌊s / planarPeriod κ q⌋ * planarPeriod κ q
        have hτ := planarPeriod_pos hκ hq
        have hr_nn : 0 ≤ r := by
          dsimp [r]; linarith [(le_div_iff₀ hτ).mp (Int.floor_le (s / planarPeriod κ q))]
        have hw_eq : periodicOrbit3D κ q s =
            transformedSemiflow κ r ![0, q, g₀ ![0, q]] := by
          rw [periodicOrbit3D_def, hg₀_eq_h q hq hq_lt_out]
        have hinv := hg₀_inv ![0, q] hq_ball r hr_nn
        rw [hw_eq]
        exact hinv.2
    · rintro ⟨hwW, hw2⟩
      refine ⟨?_, hwW⟩
      let u : Fin 2 → ℝ := ![w 0, w 1]
      have hw_eq : w = ![u 0, u 1, g₀ u] := by
        ext i; fin_cases i
        · rfl
        · rfl
        · exact hw2
      by_cases hu : u = 0
      · left; rw [hw_eq, hu, hg₀_zero]; ext i; fin_cases i <;> rfl
      · right
        obtain ⟨q, t, hq, _, ht, hflow⟩ := hg₀_back u (hW_sub hwW) hu
        refine ⟨q, hq, t, ?_⟩
        rw [hw_eq, hflow, ← periodicOrbit3D_eq_transformedSemiflow_of_nonneg hκ hq ht]
  refine ⟨U, hU_open, h0U, ?_⟩
  rw [hset_eq]
  refine isAnalyticSubmanifold_two_of_graph hW_open hW_an ?_
  refine ⟨0, h0U, ?_⟩
  have hv0 : (![(0 : Fin 3 → ℝ) 0, (0 : Fin 3 → ℝ) 1] : Fin 2 → ℝ) = 0 := by
    ext i; fin_cases i <;> rfl
  rw [hv0, hg₀_zero]; rfl

private lemma eq_periodicOrbit3D_of_planarFlow_eq {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {q q' s s' : ℝ} (hq : 0 < q) (hq' : 0 < q')
    (heq : planarFlow κ s ![0, q] = planarFlow κ s' ![0, q']) :
    periodicOrbit3D κ q s = periodicOrbit3D κ q' s' := by
  have hpot : potentialQ κ q = potentialQ κ q' := by
    have h1 := hamiltonianH_planarFlow hκ s ![0, q]
    have h2 := hamiltonianH_planarFlow hκ s' ![0, q']
    rw [heq] at h1
    simpa [hamiltonianH_def] using h1.symm.trans h2
  have hqq' : q = q' := (strictMonoOn_potentialQ_Ici (hκ 3)).injOn hq.le hq'.le hpot
  subst hqq'
  have hτ := planarPeriod_pos hκ hq
  let m : ℤ := ⌊s / planarPeriod κ q⌋
  let m' : ℤ := ⌊s' / planarPeriod κ q⌋
  let r : ℝ := s - m * planarPeriod κ q
  let r' : ℝ := s' - m' * planarPeriod κ q
  have hr_nn : 0 ≤ r := by
    dsimp [r, m]; linarith [(le_div_iff₀ hτ).mp (Int.floor_le (s / planarPeriod κ q))]
  have hr_lt : r < planarPeriod κ q := by
    dsimp [r, m]; linarith [(div_lt_iff₀ hτ).mp (Int.lt_floor_add_one (s / planarPeriod κ q))]
  have hr'_nn : 0 ≤ r' := by
    dsimp [r', m']; linarith [(le_div_iff₀ hτ).mp (Int.floor_le (s' / planarPeriod κ q))]
  have hr'_lt : r' < planarPeriod κ q := by
    dsimp [r', m']; linarith [(div_lt_iff₀ hτ).mp (Int.lt_floor_add_one (s' / planarPeriod κ q))]
  have hpr : planarFlow κ r ![0, q] = planarFlow κ s ![0, q] := by
    have hs : s = r + (m : ℝ) * planarPeriod κ q := by dsimp [r, m]; ring
    conv_rhs => rw [hs]
    rw [planarFlow_add hκ, (planarFlow_eq_self_iff_int_mul hκ hq _).mpr ⟨m, rfl⟩]
  have hpr' : planarFlow κ r' ![0, q] = planarFlow κ s' ![0, q] := by
    have hs' : s' = r' + (m' : ℝ) * planarPeriod κ q := by dsimp [r', m']; ring
    conv_rhs => rw [hs']
    rw [planarFlow_add hκ, (planarFlow_eq_self_iff_int_mul hκ hq _).mpr ⟨m', rfl⟩]
  have hdiff : planarFlow κ (r - r') ![0, q] = ![0, q] := by
    calc planarFlow κ (r - r') ![0, q]
      _ = planarFlow κ (-r' + r) ![0, q] := by ring_nf
      _ = planarFlow κ (-r') (planarFlow κ r ![0, q]) := planarFlow_add hκ (-r') r ![0, q]
      _ = planarFlow κ (-r') (planarFlow κ r' ![0, q]) := by rw [hpr, heq, ← hpr']
      _ = planarFlow κ (-r' + r') ![0, q] := (planarFlow_add hκ (-r') r' ![0, q]).symm
      _ = ![0, q] := by simp [planarFlow_zero hκ]
  obtain ⟨n, hn⟩ := (planarFlow_eq_self_iff_int_mul hκ hq (r - r')).mp hdiff
  have hn_lt : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (by rw [← hn, one_mul]; linarith) hτ.le
  have hn_gt : (-1 : ℝ) < (n : ℝ) := lt_of_mul_lt_mul_right (by rw [← hn]; linarith) hτ.le
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn_lt
    have h2 : -1 < n := by exact_mod_cast hn_gt
    omega
  have hrr' : r = r' := by rw [hn0, Int.cast_zero, zero_mul] at hn; linarith
  simp only [periodicOrbit3D_def]
  change transformedSemiflow κ r ![0, q, poincareFixedPoint κ q] =
    transformedSemiflow κ r' ![0, q, poincareFixedPoint κ q]
  rw [hrr']

private lemma isAnalyticSubmanifold_transformedCenterSurface_away_zero {κ : Fin 4 → ℝ}
    (hκ : ∀ i, 0 < κ i) {q₀ : ℝ} (hq₀ : 0 < q₀) (t₀ : ℝ) :
    ∃ U : Set (Fin 3 → ℝ), IsOpen U ∧ periodicOrbit3D κ q₀ t₀ ∈ U ∧
      TauCeti.IsAnalyticSubmanifold 2 (transformedCenterSurface κ ∩ U) := by
  have hτ₀ := planarPeriod_pos hκ hq₀
  let r₀ : ℝ := t₀ - ⌊t₀ / planarPeriod κ q₀⌋ * planarPeriod κ q₀
  let s₀ : ℝ := r₀ + planarPeriod κ q₀
  have hr₀_nn : 0 ≤ r₀ := by
    dsimp [r₀]; linarith [(le_div_iff₀ hτ₀).mp (Int.floor_le (t₀ / planarPeriod κ q₀))]
  have hs₀ : 0 < s₀ := by dsimp [s₀]; linarith
  have hw₀_eq : periodicOrbit3D κ q₀ t₀ =
      transformedSemiflow κ s₀ ![0, q₀, poincareFixedPoint κ q₀] := by
    have hrem : s₀ - ⌊s₀ / planarPeriod κ q₀⌋ * planarPeriod κ q₀ = r₀ := by
      have hdiv : s₀ / planarPeriod κ q₀ = t₀ / planarPeriod κ q₀ -
          (⌊t₀ / planarPeriod κ q₀⌋ : ℝ) + 1 := by
        dsimp [s₀, r₀]
        rw [add_div, sub_div, mul_div_cancel_right₀ _ hτ₀.ne', div_self hτ₀.ne']
        rfl
      have hfl : ⌊s₀ / planarPeriod κ q₀⌋ = 1 := by
        rw [Int.floor_eq_iff, Int.cast_one]
        refine ⟨?_, ?_⟩
        · have := Int.floor_le (t₀ / planarPeriod κ q₀)
          rw [hdiv]; linarith
        · have := Int.lt_floor_add_one (t₀ / planarPeriod κ q₀)
          rw [hdiv]; linarith
      rw [hfl, Int.cast_one, one_mul]; dsimp [s₀]; ring
    have h1 : periodicOrbit3D κ q₀ s₀ =
        transformedSemiflow κ s₀ ![0, q₀, poincareFixedPoint κ q₀] :=
      periodicOrbit3D_eq_transformedSemiflow_of_nonneg hκ hq₀ hs₀.le
    have h2 : periodicOrbit3D κ q₀ s₀ = periodicOrbit3D κ q₀ t₀ := by
      simp only [periodicOrbit3D_def, hrem]; rfl
    exact h2.symm.trans h1
  let F : ℝ × ℝ → Fin 3 → ℝ :=
    fun qs ↦ transformedSemiflow κ qs.2 ![0, qs.1, poincareFixedPoint κ qs.1]
  let π₁₂ : ℝ × ℝ → Fin 2 → ℝ := fun qs ↦ planarFlow κ qs.2 ![0, qs.1]
  have hπ_an : AnalyticOnNhd ℝ π₁₂ (Ioi 0 ×ˢ univ) := fun qs _ ↦ by
    have harg : AnalyticAt ℝ (fun u : ℝ × ℝ ↦ (![(0 : ℝ), u.1], u.2)) qs :=
      (analyticAt_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨analyticAt_const, analyticAt_fst⟩)).prod
        analyticAt_snd
    exact AnalyticAt.comp
      (g := fun p : (Fin 2 → ℝ) × ℝ ↦ planarFlow κ p.2 p.1)
      (f := fun u : ℝ × ℝ ↦ (![(0 : ℝ), u.1], u.2))
      (analyticOnNhd_planarFlow hκ (![0, qs.1], qs.2) (mem_univ _)) harg
  have hF_an : AnalyticOnNhd ℝ F (Ioi 0 ×ˢ Ioi 0) := fun qs ⟨hqs1, hqs2⟩ ↦ by
    have harg : AnalyticAt ℝ
        (fun u : ℝ × ℝ ↦ (![(0 : ℝ), u.1, poincareFixedPoint κ u.1], u.2)) qs := by
      refine (analyticAt_pi_iff.mpr fun i ↦ ?_).prod analyticAt_snd
      fin_cases i
      · exact analyticAt_const
      · exact analyticAt_fst
      · exact (analyticOnNhd_poincareFixedPoint hκ qs.1 hqs1).comp analyticAt_fst
    exact AnalyticAt.comp
      (g := fun p : (Fin 3 → ℝ) × ℝ ↦ transformedSemiflow κ p.2 p.1)
      (f := fun u : ℝ × ℝ ↦ (![(0 : ℝ), u.1, poincareFixedPoint κ u.1], u.2))
      (analyticOnNhd_transformedSemiflow hκ
        (![0, qs.1, poincareFixedPoint κ qs.1], qs.2) ⟨mem_univ _, hqs2⟩) harg
  let u₀ : Fin 2 → ℝ := π₁₂ (q₀, s₀)
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hH := hamiltonianH_planarFlow hκ s₀ ![0, q₀]
    change hamiltonianH κ u₀ = hamiltonianH κ ![0, q₀] at hH
    rw [h0, hamiltonianH_zero] at hH
    have hpot : 0 < potentialQ κ q₀ := by
      simpa [potentialQ_zero] using strictMonoOn_potentialQ_Ici (hκ 3) le_rfl hq₀.le hq₀
    have hH0 : hamiltonianH κ ![0, q₀] = potentialQ κ q₀ := by simp [hamiltonianH_def]
    linarith
  have hπ_at : AnalyticAt ℝ π₁₂ (q₀, s₀) := hπ_an (q₀, s₀) ⟨hq₀, mem_univ _⟩
  let L : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) := fderiv ℝ π₁₂ (q₀, s₀)
  have hL : HasFDerivAt π₁₂ L (q₀, s₀) := hπ_at.differentiableAt.hasFDerivAt
  let v₁ : Fin 2 → ℝ := L (1, 0)
  let v₂ : Fin 2 → ℝ := L (0, 1)
  have hv₂_eq : v₂ = planarField κ u₀ := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ π₁₂ (q₀, s)) (L (0, 1)) s₀ := by
      have hp : HasDerivAt (fun s : ℝ ↦ (q₀, s)) (0, 1) s₀ :=
        (hasDerivAt_const s₀ q₀).prodMk (hasDerivAt_id s₀)
      exact hL.comp_hasDerivAt s₀ hp
    have hd2 : HasDerivAt (fun s : ℝ ↦ π₁₂ (q₀, s)) (planarField κ u₀) s₀ :=
      hasDerivAt_planarFlow hκ ![0, q₀] s₀
    exact hd1.unique hd2
  have hv₂_ne : v₂ ≠ 0 := by
    rw [hv₂_eq]
    intro h0
    have h1 := congrFun h0 0; have h2 := congrFun h0 1
    simp only [planarField_apply_zero, planarField_apply_one, Pi.zero_apply] at h1 h2
    have hu0_0 : u₀ 0 = 0 := (mul_eq_zero.mp h2).resolve_left (hκ 1).ne'
    have hexp1 : Real.exp (u₀ 1) = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by linarith [hκ 3]))
    have hu0_1 : u₀ 1 = 0 := by rw [← Real.log_exp (u₀ 1), hexp1, Real.log_one]
    apply hu₀_ne
    ext i; fin_cases i
    · exact hu0_0
    · exact hu0_1
  let dH : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (κ 1 * u₀ 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      (2 * κ 3 * (Real.exp (u₀ 1) - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hdH : HasFDerivAt (hamiltonianH κ) dH u₀ := hasFDerivAt_hamiltonianH κ u₀
  have hdHv₂ : dH v₂ = 0 := by
    have hp : HasDerivAt (fun s : ℝ ↦ (q₀, s)) (0, 1) s₀ :=
      (hasDerivAt_const s₀ q₀).prodMk (hasDerivAt_id s₀)
    have hcomp := hdH.comp_hasDerivAt s₀ (hL.comp_hasDerivAt s₀ hp)
    have hconst : HasDerivAt (fun s : ℝ ↦ hamiltonianH κ (π₁₂ (q₀, s))) 0 s₀ := by
      have heq : (fun s : ℝ ↦ hamiltonianH κ (π₁₂ (q₀, s))) = fun _ ↦ potentialQ κ q₀ := by
        ext s; dsimp only [π₁₂]; rw [hamiltonianH_planarFlow hκ]; simp [hamiltonianH_def]
      rw [heq]; exact hasDerivAt_const s₀ _
    exact hcomp.unique hconst
  have hdHv₁ : dH v₁ = 2 * κ 3 * (Real.exp q₀ - 1) := by
    have hp : HasDerivAt (fun q : ℝ ↦ (q, s₀)) (1, 0) q₀ :=
      (hasDerivAt_id q₀).prodMk (hasDerivAt_const q₀ s₀)
    have hcomp := hdH.comp_hasDerivAt q₀ (hL.comp_hasDerivAt q₀ hp)
    have hpot : HasDerivAt (fun q : ℝ ↦ hamiltonianH κ (π₁₂ (q, s₀)))
        (2 * κ 3 * (Real.exp q₀ - 1)) q₀ := by
      have heq : (fun q : ℝ ↦ hamiltonianH κ (π₁₂ (q, s₀))) = potentialQ κ := by
        ext q; dsimp only [π₁₂]; rw [hamiltonianH_planarFlow hκ]; simp [hamiltonianH_def]
      rw [heq]; exact hasDerivAt_potentialQ κ q₀
    exact hcomp.unique hpot
  have hdHv₁_pos : 0 < dH v₁ := by
    rw [hdHv₁]
    exact mul_pos (by linarith [hκ 3]) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hq₀))
  have hL_inj : ∀ a b : ℝ, L (a, b) = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hsplit : L (a, b) = a • v₁ + b • v₂ := by
      rw [show (a, b) = a • ((1 : ℝ), 0) + b • (0, (1 : ℝ)) by ext <;> simp]
      simp only [map_add, map_smul, v₁, v₂]
    have hd := congrArg dH hab
    rw [hsplit, map_add, map_smul, map_smul, hdHv₂, smul_eq_mul, smul_eq_mul, mul_zero,
      add_zero, map_zero] at hd
    have ha : a = 0 := (mul_eq_zero.mp hd).resolve_right hdHv₁_pos.ne'
    rw [hsplit, ha, zero_smul, zero_add] at hab
    exact ⟨ha, (smul_eq_zero.mp hab).resolve_right hv₂_ne⟩
  let det : ℝ := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
  have hdet_ne : det ≠ 0 := by
    intro hdet0
    have hA : L (v₂ 1, -v₁ 1) = 0 := by
      rw [show (v₂ 1, -v₁ 1) = v₂ 1 • ((1 : ℝ), 0) + (-v₁ 1) • (0, (1 : ℝ)) by ext <;> simp]
      simp only [map_add, map_smul]
      change v₂ 1 • v₁ + (-v₁ 1) • v₂ = 0
      ext i; fin_cases i
      · change v₂ 1 * v₁ 0 + (-v₁ 1) * v₂ 0 = 0; dsimp [det] at hdet0; linarith
      · change v₂ 1 * v₁ 1 + (-v₁ 1) * v₂ 1 = 0; ring
    have hB : L (-v₂ 0, v₁ 0) = 0 := by
      rw [show (-v₂ 0, v₁ 0) = (-v₂ 0) • ((1 : ℝ), 0) + v₁ 0 • (0, (1 : ℝ)) by ext <;> simp]
      simp only [map_add, map_smul]
      change (-v₂ 0) • v₁ + v₁ 0 • v₂ = 0
      ext i; fin_cases i
      · change (-v₂ 0) * v₁ 0 + v₁ 0 * v₂ 0 = 0; ring
      · change (-v₂ 0) * v₁ 1 + v₁ 0 * v₂ 1 = 0; dsimp [det] at hdet0; linarith
    have hv₂1 : v₂ 1 = 0 := (hL_inj _ _ hA).1
    have hv₂0 : v₂ 0 = 0 := by linarith [(hL_inj _ _ hB).1]
    apply hv₂_ne; ext i; fin_cases i
    · exact hv₂0
    · exact hv₂1
  have hL_apply : ∀ a b : ℝ, L (a, b) = ![a * v₁ 0 + b * v₂ 0, a * v₁ 1 + b * v₂ 1] := by
    intro a b
    rw [show (a, b) = a • ((1 : ℝ), 0) + b • (0, (1 : ℝ)) by ext <;> simp]
    simp only [map_add, map_smul]
    change a • v₁ + b • v₂ = _
    ext i; fin_cases i <;> simp [smul_eq_mul]
  let L_inv : (Fin 2 → ℝ) → ℝ × ℝ := fun y ↦
    ((v₂ 1 * y 0 - v₂ 0 * y 1) / det, (-v₁ 1 * y 0 + v₁ 0 * y 1) / det)
  let L_equiv : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    { toFun := L
      invFun := L_inv
      map_add' := L.map_add
      map_smul' := L.map_smul
      left_inv := fun ⟨a, b⟩ ↦ by
        simp only [L_inv, hL_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ext <;> (field_simp [hdet_ne]; dsimp [det]; ring)
      right_inv := fun y ↦ by
        simp only [L_inv, hL_apply]
        ext i; fin_cases i <;> (simp; field_simp [hdet_ne]; dsimp [det]; ring)
      continuous_toFun := L.continuous
      continuous_invFun := by
        dsimp only [L_inv]
        fun_prop }
  have hL_eq : fderiv ℝ π₁₂ (q₀, s₀) = (L_equiv : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ)) := rfl
  obtain ⟨Θ, hΘ_coe, hΘ_src0, hΘ_sub, _, hΘ_symm_an⟩ :=
    hπ_at.exists_openPartialHomeomorph hL_eq ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hq₀, hs₀⟩)
  let W : Set (Fin 2 → ℝ) := Θ.target ∩ {(0 : Fin 2 → ℝ)}ᶜ
  have hW_open : IsOpen W := Θ.open_target.inter isClosed_singleton.isOpen_compl
  have hu₀_W : u₀ ∈ W := by
    have hsrc : Θ (q₀, s₀) ∈ Θ.target := Θ.map_source hΘ_src0
    rw [hΘ_coe] at hsrc
    exact ⟨hsrc, hu₀_ne⟩
  let g_loc : (Fin 2 → ℝ) → ℝ := fun v ↦ (F (Θ.symm v)) 2
  have hg_loc_an : AnalyticOnNhd ℝ g_loc W := fun v hv ↦ by
    have hsymm_src : Θ.symm v ∈ Ioi 0 ×ˢ Ioi 0 := hΘ_sub (Θ.map_target hv.1)
    have hsymm_an : AnalyticAt ℝ Θ.symm v := hΘ_symm_an v hv.1
    have hF_at : AnalyticAt ℝ F (Θ.symm v) := hF_an (Θ.symm v) hsymm_src
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).analyticAt _).comp
      (hF_at.comp hsymm_an)
  let U : Set (Fin 3 → ℝ) := {w | ![w 0, w 1] ∈ W}
  have hproj_cont : Continuous (fun w : Fin 3 → ℝ ↦ (![w 0, w 1] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_apply 0; exact continuous_apply 1]
  have hU_open : IsOpen U := hW_open.preimage hproj_cont
  have hw₀_proj : ![periodicOrbit3D κ q₀ t₀ 0, periodicOrbit3D κ q₀ t₀ 1] = u₀ := by
    rw [hw₀_eq]; exact transformedSemiflow_proj_planarFlow hκ hs₀.le _
  have hw₀_U : periodicOrbit3D κ q₀ t₀ ∈ U := by
    change ![periodicOrbit3D κ q₀ t₀ 0, periodicOrbit3D κ q₀ t₀ 1] ∈ W
    rwa [hw₀_proj]
  have hset_eq : transformedCenterSurface κ ∩ U =
      {w : Fin 3 → ℝ | ![w 0, w 1] ∈ W ∧ w 2 = g_loc ![w 0, w 1]} := by
    ext w
    simp only [mem_inter_iff, mem_transformedCenterSurface_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨rfl | ⟨q, hq, s, rfl⟩, hwW⟩
      · exfalso; apply hwW.2
        ext i; fin_cases i <;> rfl
      · refine ⟨hwW, ?_⟩
        let u : Fin 2 → ℝ := ![periodicOrbit3D κ q s 0, periodicOrbit3D κ q s 1]
        have hu_mem : u ∈ Θ.target := hwW.1
        let p' : ℝ × ℝ := Θ.symm u
        have hmem' : p' ∈ Ioi (0 : ℝ) ×ˢ Ioi 0 := hΘ_sub (Θ.map_target hu_mem)
        have hright : planarFlow κ p'.2 ![0, p'.1] = u := by
          change π₁₂ p' = u
          rw [← hΘ_coe]
          exact Θ.right_inv hu_mem
        have hleft : planarFlow κ s ![0, q] = u :=
          (periodicOrbit3D_proj_planarFlow hκ hq s).symm
        have heq_orb := eq_periodicOrbit3D_of_planarFlow_eq hκ hq hmem'.1 (hleft.trans hright.symm)
        have hu_eq : ![transformedSemiflow κ p'.2 ![0, p'.1, poincareFixedPoint κ p'.1] 0,
            transformedSemiflow κ p'.2 ![0, p'.1, poincareFixedPoint κ p'.1] 1] = u := by
          rw [← periodicOrbit3D_eq_transformedSemiflow_of_nonneg hκ hmem'.1 hmem'.2.le, ← heq_orb]
        rw [heq_orb, periodicOrbit3D_eq_transformedSemiflow_of_nonneg hκ hmem'.1 hmem'.2.le, hu_eq]
    · rintro ⟨hwW, hw2⟩
      refine ⟨?_, hwW⟩
      right
      let p' : ℝ × ℝ := Θ.symm ![w 0, w 1]
      have hmem' : p' ∈ Ioi (0 : ℝ) ×ˢ Ioi 0 := hΘ_sub (Θ.map_target hwW.1)
      refine ⟨p'.1, hmem'.1, p'.2, ?_⟩
      rw [periodicOrbit3D_eq_transformedSemiflow_of_nonneg hκ hmem'.1 hmem'.2.le]
      have hproj_eq : ![F p' 0, F p' 1] = ![w 0, w 1] := by
        rw [show ![F p' 0, F p' 1] = π₁₂ p' from
          transformedSemiflow_proj_planarFlow hκ hmem'.2.le _, ← hΘ_coe]
        exact Θ.right_inv hwW.1
      ext i; fin_cases i
      · exact (congrFun hproj_eq 0).symm
      · exact (congrFun hproj_eq 1).symm
      · exact hw2
  refine ⟨U, hU_open, hw₀_U, ?_⟩
  rw [hset_eq]
  refine isAnalyticSubmanifold_two_of_graph hW_open hg_loc_an ?_
  refine ⟨periodicOrbit3D κ q₀ t₀, hw₀_U, ?_⟩
  have h1 : periodicOrbit3D κ q₀ t₀ ∈ transformedCenterSurface κ ∩ U :=
    ⟨periodicOrbit3D_mem_transformedCenterSurface hq₀ t₀, hw₀_U⟩
  rw [hset_eq] at h1
  exact h1.2

/-- **Global two-dimensional real-analyticity of `\mathcal{C}`**:
`transformedCenterSurface κ` is a two-dimensional real-analytic submanifold of `ℝ³`. -/
theorem isAnalyticSubmanifold_transformedCenterSurface {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    TauCeti.IsAnalyticSubmanifold 2 (transformedCenterSurface κ) := by
  refine TauCeti.isAnalyticSubmanifold_of_locally_isAnalyticSubmanifold
    ⟨0, zero_mem_transformedCenterSurface κ⟩ fun w hw ↦ ?_
  rcases hw with rfl | ⟨q₀, hq₀, t₀, rfl⟩
  · exact isAnalyticSubmanifold_transformedCenterSurface_near_zero hκ
  · exact isAnalyticSubmanifold_transformedCenterSurface_away_zero hκ hq₀ t₀

/-! ## 3. Global Invariant Surface `\mathcal{M}` in Original Coordinates -/

/-- The global invariant center manifold `\mathcal{M} = \Psi^{-1}(\mathcal{C})` in original
coordinates `(x, y, z)`. -/
@[expose] noncomputable def centerManifold (κ : Fin 4 → ℝ) : Set (Fin 3 → ℝ) :=
  coordPsiInv κ '' transformedCenterSurface κ

theorem centerManifold_def (κ : Fin 4 → ℝ) :
    centerManifold κ = coordPsiInv κ '' transformedCenterSurface κ := rfl

/-- Membership characterization of `centerManifold κ` when `∀ i, 0 < κ i`. -/
theorem mem_centerManifold_iff {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {x : Fin 3 → ℝ} :
    x ∈ centerManifold κ ↔ x ∈ xyPosSet ∧ coordPsi κ x ∈ transformedCenterSurface κ := by
  refine ⟨?_, fun ⟨hx_xy, hx_C⟩ ↦ ⟨coordPsi κ x, hx_C, coordPsiInv_coordPsi hκ hx_xy⟩⟩
  rintro ⟨w, hw_C, rfl⟩
  exact ⟨coordPsiInv_mem_xyPosSet hκ w, by rwa [coordPsi_coordPsiInv hκ]⟩

/-- Periodic orbits `\Psi^{-1} \circ \gamma_q` foliating `centerManifold κ` for `q > 0`. -/
@[expose] noncomputable def origPeriodicOrbit (κ : Fin 4 → ℝ) (q t : ℝ) : Fin 3 → ℝ :=
  coordPsiInv κ (periodicOrbit3D κ q t)

theorem origPeriodicOrbit_def (κ : Fin 4 → ℝ) (q t : ℝ) :
    origPeriodicOrbit κ q t = coordPsiInv κ (periodicOrbit3D κ q t) := rfl

/-- `posEquilibrium κ` lies on `centerManifold κ` when `∀ i, 0 < κ i` and `κ 0 = κ 1 + κ 2`. -/
@[simp] theorem posEquilibrium_mem_centerManifold {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) :
    posEquilibrium κ ∈ centerManifold κ :=
  ⟨0, zero_mem_transformedCenterSurface κ, coordPsiInv_zero_eq_posEquilibrium hκ hcrit⟩

/-- Every point on `origPeriodicOrbit κ q` (`q > 0`) lies on `centerManifold κ`. -/
theorem origPeriodicOrbit_mem_centerManifold {κ : Fin 4 → ℝ} {q : ℝ} (hq : 0 < q) (t : ℝ) :
    origPeriodicOrbit κ q t ∈ centerManifold κ :=
  ⟨periodicOrbit3D κ q t, periodicOrbit3D_mem_transformedCenterSurface hq t, rfl⟩

/-- Every point of `origPeriodicOrbit κ q` (`q > 0`) avoids `posEquilibrium κ`. -/
theorem origPeriodicOrbit_ne_posEquilibrium {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    origPeriodicOrbit κ q t ≠ posEquilibrium κ := by
  intro heq
  have h1 := congrArg (coordPsi κ) heq
  rw [origPeriodicOrbit_def, coordPsi_coordPsiInv hκ, coordPsi_posEquilibrium_eq_zero hκ hcrit]
    at h1
  have hH := hamiltonianH_planarFlow hκ t ![0, q]
  have hproj := periodicOrbit3D_proj_planarFlow hκ hq t
  have hw01 : (![periodicOrbit3D κ q t 0, periodicOrbit3D κ q t 1] : Fin 2 → ℝ) = 0 := by
    rw [h1]; ext i; fin_cases i <;> rfl
  rw [hproj] at hw01
  rw [hw01, hamiltonianH_zero] at hH
  have hpot : 0 < potentialQ κ q := by
    simpa [potentialQ_zero] using strictMonoOn_potentialQ_Ici (hκ 3) le_rfl hq.le hq
  have hH0 : hamiltonianH κ ![0, q] = potentialQ κ q := by simp [hamiltonianH_def]
  linarith

/-- Periodicity `origPeriodicOrbit κ q (t + \tau_q) = origPeriodicOrbit κ q t`. -/
theorem origPeriodicOrbit_periodic {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    Function.Periodic (origPeriodicOrbit κ q) (planarPeriod κ q) := fun t ↦ by
  simp only [origPeriodicOrbit_def, periodicOrbit3D_periodic hκ hq t]

/-- Minimality of `\tau_q` as the period of `origPeriodicOrbit κ q`. -/
theorem origPeriodicOrbit_eq_self_iff_int_mul {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ}
    (hq : 0 < q) (t : ℝ) :
    origPeriodicOrbit κ q t = origPeriodicOrbit κ q 0 ↔ ∃ n : ℤ, t = n * planarPeriod κ q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (coordPsi κ) h
    simp only [origPeriodicOrbit_def, coordPsi_coordPsiInv hκ] at h'
    exact (periodicOrbit3D_eq_self_iff_int_mul hκ hq t).mp h'
  · rw [origPeriodicOrbit_def, (periodicOrbit3D_eq_self_iff_int_mul hκ hq t).mpr h]; rfl

/-- Nonconstancy of `origPeriodicOrbit κ q` (`q > 0`): at half-period `\tau_q / 2`, the orbit
takes a strictly different point from `t = 0`. -/
theorem origPeriodicOrbit_halfPeriod_ne_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ}
    (hq : 0 < q) :
    origPeriodicOrbit κ q (planarPeriod κ q / 2) ≠ origPeriodicOrbit κ q 0 := by
  intro h
  have hper := (origPeriodicOrbit_eq_self_iff_int_mul hκ hq (planarPeriod κ q / 2)).mp h
  obtain ⟨n, hn⟩ := hper
  have hτ := planarPeriod_pos hκ hq
  have hhalf : (n : ℝ) = 1 / 2 := mul_right_cancel₀ hτ.ne' (by linarith)
  have h1 : (2 : ℤ) * n = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 1)
  omega

/-- Global two-sided ODE solution property `HasDerivAt (origPeriodicOrbit κ q)
(verticalHopfField κ (origPeriodicOrbit κ q t)) t` at critical rates. -/
theorem hasDerivAt_origPeriodicOrbit {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (hcrit : κ 0 = κ 1 + κ 2)
    {q : ℝ} (hq : 0 < q) (t : ℝ) :
    HasDerivAt (origPeriodicOrbit κ q) (verticalHopfField κ (origPeriodicOrbit κ q t)) t :=
  hasDerivAt_coordPsiInv_comp hκ hcrit (hasDerivAt_periodicOrbit3D hκ hq t)

/-- Real-analyticity of `origPeriodicOrbit κ q` on all of `ℝ` when `q > 0`. -/
theorem analyticOnNhd_origPeriodicOrbit {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ} (hq : 0 < q) :
    AnalyticOnNhd ℝ (origPeriodicOrbit κ q) univ := fun t _ ↦
  (analyticAt_coordPsiInv κ _).comp (analyticOnNhd_periodicOrbit3D hκ hq t (mem_univ t))

/-- Every periodic orbit `origPeriodicOrbit κ q` (`q > 0`) lies inside the open positive orthant
`posOrthant3`. -/
theorem origPeriodicOrbit_mem_posOrthant3 {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    origPeriodicOrbit κ q t ∈ posOrthant3 := by
  let γ := origPeriodicOrbit κ q
  have hxy : ∀ s : ℝ, γ s ∈ xyPosSet := fun s ↦ coordPsiInv_mem_xyPosSet hκ _
  have hτ := planarPeriod_pos hκ hq
  have hcont : Continuous (fun s ↦ γ s 2) :=
    (continuous_apply 2).comp (continuous_iff_continuousAt.mpr fun s ↦
      (analyticOnNhd_origPeriodicOrbit hκ hq s (mem_univ s)).continuousAt)
  obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn (s := Icc 0 (planarPeriod κ q))
    ⟨0, left_mem_Icc.mpr hτ.le⟩ hcont.continuousOn
  have hmin_univ : IsMinOn (fun s ↦ γ s 2) univ t_min := fun s _ ↦ by
    let m : ℤ := ⌊s / planarPeriod κ q⌋
    let r : ℝ := s - m * planarPeriod κ q
    have hr_icc : r ∈ Icc 0 (planarPeriod κ q) := by
      refine ⟨?_, ?_⟩
      · dsimp [r, m]; linarith [(le_div_iff₀ hτ).mp (Int.floor_le (s / planarPeriod κ q))]
      · dsimp [r, m]
        linarith [(div_lt_iff₀ hτ).mp (Int.lt_floor_add_one (s / planarPeriod κ q))]
    have hper_s : γ s = γ r := by
      have hs : s = r + (m : ℝ) * planarPeriod κ q := by dsimp [r, m]; ring
      rw [hs]
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih =>
          rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc]
          exact (origPeriodicOrbit_periodic hκ hq _).trans ih
      | pred k ih =>
          rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc]
          have hstep := origPeriodicOrbit_periodic hκ hq
            (r + (-(k : ℕ) : ℤ) * planarPeriod κ q - planarPeriod κ q)
          rw [sub_add_cancel] at hstep
          exact hstep.symm.trans ih
    change γ t_min 2 ≤ γ s 2
    rw [hper_s]
    exact ht_min hr_icc
  have hderiv2 : verticalHopfField κ (γ t_min) 2 = 0 :=
    (hmin_univ.isLocalMin univ_mem).hasDerivAt_eq_zero
      (hasDerivAt_pi.mp (hasDerivAt_origPeriodicOrbit hκ hcrit hq t_min) 2)
  have hmin_pos : 0 < γ t_min 2 := by
    by_contra hle; push Not at hle
    have hneg : γ t_min 2 * (-κ 2 * γ t_min 1 - κ 0 * γ t_min 0) + 2 * κ 3 > 0 := by
      have hx0 := (hxy t_min).1; have hx1 := (hxy t_min).2
      have h0 := hκ 0; have h2 := hκ 2; have h3 := hκ 3
      have hterm : 0 ≤ γ t_min 2 * (-κ 2 * γ t_min 1 - κ 0 * γ t_min 0) :=
        mul_nonneg_of_nonpos_of_nonpos hle (by nlinarith)
      linarith
    simp only [verticalHopfField_apply_two] at hderiv2
    linarith
  have ht2_pos : 0 < γ t 2 := lt_of_lt_of_le hmin_pos (hmin_univ (mem_univ t))
  intro i; fin_cases i
  · exact (hxy t).1
  · exact (hxy t).2
  · exact ht2_pos

/-- Inclusion of the global center manifold in the open positive orthant: `\mathcal{M} \subseteq
\mathbb{R}^3_+`. -/
theorem centerManifold_subset_posOrthant3 {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) :
    centerManifold κ ⊆ posOrthant3 := by
  rintro x ⟨w, rfl | ⟨q, hq, t, rfl⟩, rfl⟩
  · rw [coordPsiInv_zero_eq_posEquilibrium hκ hcrit]
    exact posEquilibrium_mem_posOrthant3 hκ
  · exact origPeriodicOrbit_mem_posOrthant3 hκ hcrit hq t

/-- **Global two-dimensional real-analyticity of `\mathcal{M}`**:
`centerManifold κ` is a two-dimensional real-analytic submanifold of `ℝ³`. -/
theorem isAnalyticSubmanifold_centerManifold {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) :
    TauCeti.IsAnalyticSubmanifold 2 (centerManifold κ) := by
  have hC := isAnalyticSubmanifold_transformedCenterSurface hκ
  let φ := coordPsiOpenPartialHomeomorph κ hκ
  refine ⟨⟨posEquilibrium κ, posEquilibrium_mem_centerManifold hκ hcrit⟩, by decide, ?_⟩
  intro x hx
  obtain ⟨hx_xy, hx_C⟩ := (mem_centerManifold_iff hκ).mp hx
  obtain ⟨e, he_src, he_chart⟩ := hC.exists_isAnalyticChart (coordPsi κ x) hx_C
  let e' := φ.trans e
  refine ⟨e', ⟨hx_xy, he_src⟩, ⟨?_, ?_, ?_⟩⟩
  · intro y hy
    change AnalyticAt ℝ (fun z ↦ e (coordPsi κ z)) y
    exact (he_chart.analyticOnNhd _ hy.2).comp (analyticAt_coordPsi hy.1)
  · intro z hz
    change AnalyticAt ℝ (fun u ↦ coordPsiInv κ (e.symm u)) z
    exact (analyticAt_coordPsiInv κ _).comp (he_chart.analyticOnNhd_symm _ hz.1)
  · intro y hy
    change (∀ i : Fin 3, 2 ≤ i.val → e (coordPsi κ y) i = 0) ↔ y ∈ centerManifold κ
    have hy_xy : y ∈ xyPosSet := hy.1
    have hy_e : coordPsi κ y ∈ e.source := hy.2
    rw [mem_centerManifold_iff hκ, and_iff_right hy_xy]
    exact (he_chart.mem_iff hy_e).symm

/-- Shift relation `origPeriodicOrbit κ q (t + s) = origSemiflow κ t (origPeriodicOrbit κ q s)` for
`t ≥ 0` and `q > 0`. -/
theorem origPeriodicOrbit_eq_origSemiflow_of_nonneg {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    origPeriodicOrbit κ q (t + s) = origSemiflow κ t (origPeriodicOrbit κ q s) := by
  have hx_pos := origPeriodicOrbit_mem_posOrthant3 hκ hcrit hq s
  rw [origSemiflow_eq_coordPsiInv_transformedSemiflow hκ hcrit
    (posOrthant3_subset_nonnegOrthant3 hx_pos) (posOrthant3_subset_xyPosSet hx_pos) ht]
  simp only [origPeriodicOrbit_def, coordPsi_coordPsiInv hκ,
    periodicOrbit3D_add_eq_transformedSemiflow hκ hq ht s]

/-- `posEquilibrium κ` is fixed by `origSemiflow κ` for all `t ≥ 0`. -/
@[simp] theorem origSemiflow_posEquilibrium {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {t : ℝ} (ht : 0 ≤ t) :
    origSemiflow κ t (posEquilibrium κ) = posEquilibrium κ := by
  have hx_pos := posEquilibrium_mem_posOrthant3 hκ
  rw [origSemiflow_eq_coordPsiInv_transformedSemiflow hκ hcrit
    (posOrthant3_subset_nonnegOrthant3 hx_pos) (posOrthant3_subset_xyPosSet hx_pos) ht,
    coordPsi_posEquilibrium_eq_zero hκ hcrit, transformedSemiflow_zero_state hκ ht,
    coordPsiInv_zero_eq_posEquilibrium hκ hcrit]

/-- Forward invariance of `centerManifold κ` under `origSemiflow κ`. -/
theorem origSemiflow_mem_centerManifold {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ} (hx : x ∈ centerManifold κ) {t : ℝ}
    (ht : 0 ≤ t) : origSemiflow κ t x ∈ centerManifold κ := by
  obtain ⟨hx_xy, hx_C⟩ := (mem_centerManifold_iff hκ).mp hx
  have hx_nn := posOrthant3_subset_nonnegOrthant3 (centerManifold_subset_posOrthant3 hκ hcrit hx)
  rw [origSemiflow_eq_coordPsiInv_transformedSemiflow hκ hcrit hx_nn hx_xy ht]
  exact ⟨transformedSemiflow κ t (coordPsi κ x),
    transformedSemiflow_mem_transformedCenterSurface hκ hx_C ht, rfl⟩

/-- **Invariant foliation of `\mathcal{M}`**: under `∀ i, 0 < κ i` and `κ 0 = κ 1 + κ 2`,
1. `centerManifold κ` is forward invariant under `origSemiflow κ`,
2. every point `x ∈ centerManifold κ` lies on a complete `T`-periodic (`0 < T`) solution of
   `verticalHopfField κ` inside `centerManifold κ`, and
3. every `x ∈ centerManifold κ \ {posEquilibrium κ}` lies on a nonconstant periodic orbit
   `origPeriodicOrbit κ q` (`0 < q`) with minimal positive period `planarPeriod κ q` inside
   `centerManifold κ`. -/
theorem centerManifold_invariant_and_periodic {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ} (hx : x ∈ centerManifold κ) :
    (∀ t ≥ (0 : ℝ), origSemiflow κ t x ∈ centerManifold κ) ∧
    (∃ γ : ℝ → Fin 3 → ℝ, ∃ T > (0 : ℝ),
      Function.Periodic γ T ∧ γ 0 = x ∧
        ∀ t : ℝ, γ t ∈ centerManifold κ ∧ HasDerivAt γ (verticalHopfField κ (γ t)) t) ∧
    (x ≠ posEquilibrium κ →
      ∃ q > (0 : ℝ), ∃ s : ℝ, x = origPeriodicOrbit κ q s ∧
        0 < planarPeriod κ q ∧
        Function.Periodic (origPeriodicOrbit κ q) (planarPeriod κ q) ∧
        origPeriodicOrbit κ q (planarPeriod κ q / 2) ≠ origPeriodicOrbit κ q 0 ∧
        (∀ t : ℝ, origPeriodicOrbit κ q t ∈ centerManifold κ ∧
          HasDerivAt (origPeriodicOrbit κ q) (verticalHopfField κ (origPeriodicOrbit κ q t)) t)) :=
  by
  refine ⟨fun t ht ↦ origSemiflow_mem_centerManifold hκ hcrit hx ht, ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hx
    rcases hw with rfl | ⟨q, hq, s, rfl⟩
    · refine ⟨fun _ ↦ posEquilibrium κ, 1, one_pos, fun _ ↦ rfl,
        (coordPsiInv_zero_eq_posEquilibrium hκ hcrit).symm,
        fun t ↦ ⟨posEquilibrium_mem_centerManifold hκ hcrit, ?_⟩⟩
      simpa [verticalHopfField_posEquilibrium hκ] using hasDerivAt_const t (posEquilibrium κ)
    · refine ⟨fun t ↦ origPeriodicOrbit κ q (t + s), planarPeriod κ q, planarPeriod_pos hκ hq,
        fun t ↦ by simpa [add_right_comm] using origPeriodicOrbit_periodic hκ hq (t + s),
        by simp [origPeriodicOrbit_def],
        fun t ↦ ⟨origPeriodicOrbit_mem_centerManifold hq (t + s), ?_⟩⟩
      simpa [Function.comp_def] using
        (hasDerivAt_origPeriodicOrbit hκ hcrit hq (t + s)).scomp t ((hasDerivAt_id t).add_const s)
  · intro hne
    obtain ⟨w, hw, rfl⟩ := hx
    rcases hw with rfl | ⟨q, hq, s, rfl⟩
    · exact (hne (coordPsiInv_zero_eq_posEquilibrium hκ hcrit)).elim
    · exact ⟨q, hq, s, rfl, planarPeriod_pos hκ hq, origPeriodicOrbit_periodic hκ hq,
        origPeriodicOrbit_halfPeriod_ne_zero hκ hq,
        fun t ↦ ⟨origPeriodicOrbit_mem_centerManifold hq t,
          hasDerivAt_origPeriodicOrbit hκ hcrit hq t⟩⟩

end Papers.arxiv_2210_06119
