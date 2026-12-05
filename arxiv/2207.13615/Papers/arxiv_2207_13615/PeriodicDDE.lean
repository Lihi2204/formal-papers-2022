module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yukihiko Nakata, "Period two solution for a class of distributed delay differential equations",
arXiv:2207.13615v3 (2025-02-26), https://arxiv.org/abs/2207.13615v3. Original paper copyright
(c) 2022
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2207_13615.Defs
public import Papers.arxiv_2207_13615.SeparableDefs
public import Papers.arxiv_2207_13615.HamiltonianODE

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Period-2 Solutions, Rescalings, Hamiltonian Correspondence, and Delay-Averaged Formulations

Core characterization of period-2 solutions for `g = id` (`prop_per2_tfae`) and general `(f, g)`
(`IsGenSepHamSol.eq_of_eq_at`, `isDDESol_add_sub_one_eq_const_of_even`,
`isDDESol_even_of_add_sub_one_eq_const`, `prop_per2_dde_iff`), the zero-integral invariant
(`lem_inv`), odd-harmonic parametric rescalings (`prop_odd_rescaling_of_add_sub_one_eq_const`,
`isParamSol_odd_rescaling`, `isLeast_periodic_odd_rescaling`,
`not_isLeast_periodic_two_of_odd_rescaling`), the Lipschitz-free equivalence between Special
Symmetric Periodic Solutions (SSPS) and period-2 closed orbits of the planar Hamiltonian ODE system
both for `g = id` (`isHamSol_of_isSSPS`, `isSSPS_of_isHamSol`, `exists_isSSPS_iff_exists_isHamSol`)
and for general separable `(f, g)` (`isSepHamSol_of_isDDESSPS`, `isDDESSPS_of_isSepHamSol`,
`exists_isDDESSPS_iff_exists_isSepHamSol`), and the delay-averaged ODE transformation
(`exists_isDelayAvgSol_of_isSol`, `isSol_of_isDelayAvgSol`, `isSol_on_of_isDelayAvgSolOn`).

## Main declarations

* Period-2 equivalence for `g = id` (Section 2):
  `Papers.arxiv_2207_13615.isSol_add_sub_one_eq_const_of_even`,
  `Papers.arxiv_2207_13615.isSol_even_of_add_sub_one_eq_const`,
  `Papers.arxiv_2207_13615.integral_two_eq_zero_of_isSol_periodic_two`,
  `Papers.arxiv_2207_13615.isSol_add_sub_one_eq_const_of_periodic_two`,
  `Papers.arxiv_2207_13615.prop_per2_tfae`.
* Period-2 equivalence for general `(f, g)` (Section 2):
  `Papers.arxiv_2207_13615.IsGenSepHamSol.eq_of_eq_at`,
  `Papers.arxiv_2207_13615.isDDESol_add_sub_one_eq_const_of_even`,
  `Papers.arxiv_2207_13615.isDDESol_even_of_add_sub_one_eq_const`,
  `Papers.arxiv_2207_13615.prop_per2_dde_iff`.
* Zero-integral invariant and odd-harmonic rescalings (Section 2):
  `Papers.arxiv_2207_13615.lem_inv`,
  `Papers.arxiv_2207_13615.prop_odd_rescaling_of_add_sub_one_eq_const`,
  `Papers.arxiv_2207_13615.isParamSol_odd_rescaling`,
  `Papers.arxiv_2207_13615.isLeast_periodic_odd_rescaling`,
  `Papers.arxiv_2207_13615.not_isLeast_periodic_two_of_odd_rescaling`.
* SSPS-Hamiltonian equivalence for `g = id` and general `(f, g)` (Section 3):
  `Papers.arxiv_2207_13615.isHamSol_of_isSSPS`,
  `Papers.arxiv_2207_13615.isSSPS_of_isHamSol`,
  `Papers.arxiv_2207_13615.exists_isSSPS_iff_exists_isHamSol`,
  `Papers.arxiv_2207_13615.isSepHamSol_of_isDDESSPS`,
  `Papers.arxiv_2207_13615.isDDESSPS_of_isSepHamSol`,
  `Papers.arxiv_2207_13615.exists_isDDESSPS_iff_exists_isSepHamSol`.
* Delay-averaged equivalence (Appendix B):
  `Papers.arxiv_2207_13615.exists_isDelayAvgSol_of_isSol`,
  `Papers.arxiv_2207_13615.isSol_of_isDelayAvgSol`,
  `Papers.arxiv_2207_13615.isSol_on_of_isDelayAvgSolOn`.

## Source correspondence

* `main.tex` (`arXiv:2207.13615v3`, 2025-02-26):
  - Section 2, `\label{prop:per2}`:
    `Papers.arxiv_2207_13615.IsGenSepHamSol.eq_of_eq_at`,
    `Papers.arxiv_2207_13615.isDDESol_add_sub_one_eq_const_of_even`,
    `Papers.arxiv_2207_13615.isDDESol_even_of_add_sub_one_eq_const`,
    `Papers.arxiv_2207_13615.prop_per2_dde_iff`,
    `Papers.arxiv_2207_13615.isSol_add_sub_one_eq_const_of_even`,
    `Papers.arxiv_2207_13615.isSol_even_of_add_sub_one_eq_const`,
    `Papers.arxiv_2207_13615.integral_two_eq_zero_of_isSol_periodic_two`,
    `Papers.arxiv_2207_13615.isSol_add_sub_one_eq_const_of_periodic_two`,
    `Papers.arxiv_2207_13615.prop_per2_tfae`.
  - Section 2, `\label{lem:inv}` (`main.tex:263-271`): `Papers.arxiv_2207_13615.lem_inv`.
  - Section 2, `\label{eq:req}` (`main.tex:288-294`):
    `Papers.arxiv_2207_13615.prop_odd_rescaling_of_add_sub_one_eq_const`,
    `Papers.arxiv_2207_13615.isParamSol_odd_rescaling`,
    `Papers.arxiv_2207_13615.isLeast_periodic_odd_rescaling`,
    `Papers.arxiv_2207_13615.not_isLeast_periodic_two_of_odd_rescaling`.
  - Section 3, `\label{Thm:iff}` (`main.tex:343-362`):
    `Papers.arxiv_2207_13615.isHamSol_of_isSSPS`,
    `Papers.arxiv_2207_13615.isSSPS_of_isHamSol`,
    `Papers.arxiv_2207_13615.exists_isSSPS_iff_exists_isHamSol`,
    `Papers.arxiv_2207_13615.isSepHamSol_of_isDDESSPS`,
    `Papers.arxiv_2207_13615.isDDESSPS_of_isSepHamSol`,
    `Papers.arxiv_2207_13615.exists_isDDESSPS_iff_exists_isSepHamSol`.
  - Appendix B, `\label{eq:xv}`:
    `Papers.arxiv_2207_13615.exists_isDelayAvgSol_of_isSol`,
    `Papers.arxiv_2207_13615.isSol_of_isDelayAvgSol`,
    `Papers.arxiv_2207_13615.isSol_on_of_isDelayAvgSolOn`.

## Formalization notes

* Section 2, Proposition `\label{prop:per2}` (`main.tex:211-256`): `prop_per2_dde_iff` and
  `prop_per2_tfae` include local Lipschitz regularity (`LocallyLipschitzOn`) for uniqueness of
  `(\ref{eq:HP})` (see `prop_per2_continuous_counterexample` and `README.md`), whereas Section 3
  holds under continuity `(f1-3)`, `(g1-3)` alone.
* Section 2, Proposition `\label{eq:req}` (`main.tex:288-294`): `n ∈ ℕ` is restricted to `1 ≤ n`
  so that `2 * n - 1 ≥ 1` and the rescaled period `2 / (2 * n - 1)` is positive.
-/

@[expose] public section

namespace Papers.arxiv_2207_13615

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

/-! ### Helper Lemmas -/

/-- Rewriting the unit delay integral `∫ s in 0..1, g (t - s)` as `∫ u in (t - 1)..t, g u`. -/
private lemma integral_unit_delay_eq (g : ℝ → ℝ) (t : ℝ) :
    (∫ s in (0 : ℝ)..1, g (t - s)) = ∫ u in (t - 1)..t, g u := by
  simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left g t (a := (0 : ℝ)) (b := 1)

/-- Derivative of `u ↦ ∫ s in 0..1, g (u - s)` at `t` when `g` is continuous on `[a, ∞)` with
`a < t - 1`. -/
private lemma hasDerivAt_unit_delay_of_continuousOn {g : ℝ → ℝ} {a t : ℝ} (hat : a < t - 1)
    (hg : ContinuousOn g (Set.Ici a)) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..1, g (u - s)) (g t - g (t - 1)) t := by
  have ht_gt : a < t := by linarith
  have hg_oi : ContinuousOn g (Set.Ioi a) := hg.mono Set.Ioi_subset_Ici_self
  have hint_t : IntervalIntegrable g volume a t :=
    (hg.mono (ordConnected_Ici.uIcc_subset le_rfl ht_gt.le)).intervalIntegrable
  have hint_t1 : IntervalIntegrable g volume a (t - 1) :=
    (hg.mono (ordConnected_Ici.uIcc_subset le_rfl hat.le)).intervalIntegrable
  have hd_t : HasDerivAt (fun u ↦ ∫ r in a..u, g r) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right hint_t
      (hg_oi.stronglyMeasurableAtFilter isOpen_Ioi t ht_gt)
      (hg_oi.continuousAt (isOpen_Ioi.mem_nhds ht_gt))
  have hd_t1 : HasDerivAt (fun u ↦ ∫ r in a..(u - 1), g r) (g (t - 1)) t := by
    have hd_base : HasDerivAt (fun u ↦ ∫ r in a..u, g r) (g (t - 1)) (t - 1) :=
      intervalIntegral.integral_hasDerivAt_right hint_t1
        (hg_oi.stronglyMeasurableAtFilter isOpen_Ioi (t - 1) hat)
        (hg_oi.continuousAt (isOpen_Ioi.mem_nhds hat))
    simpa only [Function.comp_def, mul_one] using
      hd_base.comp t ((hasDerivAt_id' t).sub_const 1)
  have hd_sub := hd_t.fun_sub hd_t1
  have hev : (fun u ↦ (∫ r in a..u, g r) - ∫ r in a..(u - 1), g r) =ᶠ[𝓝 t]
      fun u ↦ ∫ s in (0 : ℝ)..1, g (u - s) := by
    have hmem : Set.Ioi (a + 1) ∈ 𝓝 t := isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))
    filter_upwards [hmem] with u (hu : a + 1 < u)
    have hsub1 : [[a, u]] ⊆ Set.Ici a :=
      ordConnected_Ici.uIcc_subset le_rfl (Set.mem_Ici.mpr (by linarith))
    have hsub2 : [[a, u - 1]] ⊆ Set.Ici a :=
      ordConnected_Ici.uIcc_subset le_rfl (Set.mem_Ici.mpr (by linarith))
    have hiu : IntervalIntegrable g volume a u := (hg.mono hsub1).intervalIntegrable
    have hiu1 : IntervalIntegrable g volume a (u - 1) := (hg.mono hsub2).intervalIntegrable
    rw [integral_unit_delay_eq, intervalIntegral.integral_interval_sub_left hiu hiu1]
  exact hd_sub.congr_of_eventuallyEq hev.symm

/-- Derivative of `u ↦ ∫ s in 0..1, g (u - s)` at `t` for a globally continuous `g`. -/
private lemma hasDerivAt_unit_delay_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..1, g (u - s)) (g t - g (t - 1)) t :=
  hasDerivAt_unit_delay_of_continuousOn (a := t - 2) (by linarith) hg.continuousOn

/-- Derivative of `u ↦ x u + x (u - 1)` for a distributed DDE solution `x` with `f` continuous on
`D`. -/
private lemma isSol_add_sub_one_hasDerivAt {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hf : ContinuousOn f D) (hx : IsSol f D x) (t : ℝ) :
    HasDerivAt (fun u ↦ x u + x (u - 1)) (-∫ s in (t - 2)..t, f (x s)) t := by
  have hg : Continuous (fun s ↦ f (x s)) := hf.comp_continuous hx.continuous hx.mem_domain
  have h1 : HasDerivAt x (-∫ s in (t - 1)..t, f (x s)) t := by
    simpa only [integral_unit_delay_eq (fun u ↦ f (x u)) t] using hx.hasDerivAt t
  have h2 : HasDerivAt (fun u ↦ x (u - 1)) (-∫ s in (t - 2)..(t - 1), f (x s)) t := by
    have hbase : HasDerivAt (fun u ↦ x (u - 1))
        ((-∫ s in (0 : ℝ)..1, f (x (t - 1 - s))) * 1) t :=
      (hx.hasDerivAt (t - 1)).comp t ((hasDerivAt_id' t).sub_const 1)
    rw [mul_one, integral_unit_delay_eq (fun u ↦ f (x u)) (t - 1)] at hbase
    have hsub : t - 1 - 1 = t - 2 := by ring
    simpa only [hsub] using hbase
  have hadd := h1.fun_add h2
  have hsplit : (∫ s in (t - 2)..(t - 1), f (x s)) + (∫ s in (t - 1)..t, f (x s)) =
      ∫ s in (t - 2)..t, f (x s) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have hneg : (-∫ s in (t - 1)..t, f (x s)) + (-∫ s in (t - 2)..(t - 1), f (x s)) =
      -∫ s in (t - 2)..t, f (x s) := by
    linarith
  simpa only [hneg] using hadd

/-! ### 1. Characterization of Period-2 Solutions (Section 2) -/

/-- If a distributed DDE solution `x` is symmetric about some `t₀ : ℝ`, then `x t + x (t - 1)` is
constant across all `t : ℝ`. -/
theorem isSol_add_sub_one_eq_const_of_even {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hx : IsSol f D x) (heven : ∃ t₀ : ℝ, ∀ t : ℝ, x (t₀ + t) = x (t₀ - t)) :
    ∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c := by
  obtain ⟨t₀, ht₀⟩ := heven
  let z : ℝ → ℝ := fun t ↦ x (t₀ + t)
  have hz_sol : IsSol f D z := by
    simpa only [z, add_comm t₀] using hx.shift t₀
  have hz_even : ∀ t : ℝ, z (-t) = z t := fun t ↦ by
    simpa only [z, sub_eq_add_neg] using (ht₀ t).symm
  have hz_add_deriv : ∀ t : ℝ, HasDerivAt (fun u ↦ z u + z (u - 1)) 0 t := by
    intro t
    have h1 : HasDerivAt z (-∫ s in (0 : ℝ)..1, f (z (t - s))) t := hz_sol.hasDerivAt t
    have h2 : HasDerivAt (fun u ↦ z (u - 1)) (∫ s in (0 : ℝ)..1, f (z (t - s))) t := by
      have hneg_d : HasDerivAt (fun u ↦ z (-u))
          ((-∫ s in (0 : ℝ)..1, f (z (-(t - 1) - s))) * (-1)) (t - 1) :=
        (hz_sol.hasDerivAt (-(t - 1))).comp (t - 1) (hasDerivAt_neg (t - 1))
      have hz_fun : (fun u ↦ z (-u)) = z := funext hz_even
      rw [hz_fun] at hneg_d
      have hcomp : HasDerivAt (fun u ↦ z (u - 1))
          ((-∫ s in (0 : ℝ)..1, f (z (-(t - 1) - s))) * (-1)) t := by
        simpa only [Function.comp_def, mul_one] using
          hneg_d.comp t ((hasDerivAt_id' t).sub_const 1)
      have hInt : (-∫ s in (0 : ℝ)..1, f (z (-(t - 1) - s))) * (-1) =
          ∫ s in (0 : ℝ)..1, f (z (t - s)) := by
        have hcongr : (∫ s in (0 : ℝ)..1, f (z (-(t - 1) - s))) =
            ∫ s in (0 : ℝ)..1, f (z (t - 1 + s)) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have harg : -(t - 1) - s = -(t - 1 + s) := by ring
          rw [harg, hz_even]
        have hsub : (∫ s in (0 : ℝ)..1, f (z (t - 1 + s))) =
            ∫ s in (0 : ℝ)..1, f (z (t - s)) := by
          have h := intervalIntegral.integral_comp_sub_left (fun r ↦ f (z (t - 1 + r))) 1
            (a := (0 : ℝ)) (b := 1)
          simp only [sub_zero, sub_self] at h
          rw [← h]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have harg : t - 1 + (1 - s) = t - s := by ring
          rw [harg]
        rw [hcongr, hsub]
        ring
      simpa only [hInt] using hcomp
    have hsum := h1.fun_add h2
    have hzero : (-∫ s in (0 : ℝ)..1, f (z (t - s))) + (∫ s in (0 : ℝ)..1, f (z (t - s))) = 0 :=
      by ring
    simpa only [hzero] using hsum
  have hconst : ∀ t : ℝ, z t + z (t - 1) = z 0 + z (0 - 1) := fun t ↦
    is_const_of_deriv_eq_zero (fun u ↦ (hz_add_deriv u).differentiableAt)
      (fun u ↦ (hz_add_deriv u).deriv) t 0
  refine ⟨z 0 + z (0 - 1), fun t ↦ ?_⟩
  have ht := hconst (t - t₀)
  have ha1 : t₀ + (t - t₀) = t := by ring
  have ha2 : t₀ + (t - t₀ - 1) = t - 1 := by ring
  simpa only [z, ha1, ha2] using ht

/-- Under local Lipschitz regularity of `f` on `D`, if a distributed DDE solution `x` satisfies
`x t + x (t - 1) = c` everywhere, then `x` is symmetric about some `t₀ : ℝ`. -/
theorem isSol_even_of_add_sub_one_eq_const {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hLip : LocallyLipschitzOn D f) (hx : IsSol f D x)
    (hadd : ∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c) :
    ∃ t₀ : ℝ, ∀ t : ℝ, x (t₀ + t) = x (t₀ - t) := by
  obtain ⟨c, hc⟩ := hadd
  have hf_cont : ContinuousOn f D := hLip.continuousOn
  let y : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, f (x (t - s))
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (f (x t) - f (c - x t)) t := by
    intro t
    have hg : Continuous (fun s ↦ f (x s)) := hf_cont.comp_continuous hx.continuous hx.mem_domain
    have hd := hasDerivAt_unit_delay_of_continuous hg t
    have hsub : x (t - 1) = c - x t := by linarith [hc t]
    simpa only [y, hsub] using hd
  have hgen : IsGeneralHamSol f D c x y := by
    intro t
    have hsub_mem : c - x t ∈ D := by
      have hsub : c - x t = x (t - 1) := by linarith [hc t]
      rw [hsub]
      exact hx.mem_domain (t - 1)
    exact ⟨hx.mem_domain t, hsub_mem, hx.hasDerivAt t, hy_deriv t⟩
  have hper : Function.Periodic x 2 := periodic_two_of_add_shift_eq_const hc
  obtain ⟨t₀, _, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_two⟩ hx.continuous.continuousOn
  have ht₀_global : IsMaxOn x Set.univ t₀ := by
    intro t _
    let k : ℤ := ⌊t / 2⌋
    let s : ℝ := t - k * 2
    have hdiv : 0 ≤ t / 2 - k ∧ t / 2 - k < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    have hxs : x t = x s := (hper.sub_int_mul_eq k).symm
    change x t ≤ x t₀
    rw [hxs]
    exact ht₀_max hs_mem
  have hy₀ : y t₀ = 0 := by
    have hderiv0 : deriv x t₀ = 0 := (ht₀_global.isLocalMax Filter.univ_mem).deriv_eq_zero
    have hderiv : deriv x t₀ = -y t₀ := (hx.hasDerivAt t₀).deriv
    linarith
  let x₁ : ℝ → ℝ := fun t ↦ x (t₀ + t)
  let y₁ : ℝ → ℝ := fun t ↦ y (t₀ + t)
  let x₂ : ℝ → ℝ := fun t ↦ x (t₀ - t)
  let y₂ : ℝ → ℝ := fun t ↦ -y (t₀ - t)
  have h₁ : IsGeneralHamSol f D c x₁ y₁ := by
    simpa only [x₁, y₁, add_comm t₀] using hgen.shift t₀
  have h₂ : IsGeneralHamSol f D c x₂ y₂ := by
    simpa only [x₂, y₂, add_comm t₀, sub_eq_add_neg] using (hgen.shift t₀).rev_snd_neg
  have hx_eq := (IsGeneralHamSol.eq_of_eq_at hLip h₁ h₂ (t₀ := 0)
    (by simp only [x₁, x₂, add_zero, sub_zero])
    (by simp only [y₁, y₂, add_zero, sub_zero, hy₀, neg_zero])).1
  exact ⟨t₀, fun t ↦ congrFun hx_eq t⟩

/-- For any `2`-periodic distributed DDE solution `x` with `f` continuous on `D`, the integral of
`f (x s)` over any length-`2` interval vanishes identically. -/
theorem integral_two_eq_zero_of_isSol_periodic_two {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hf : ContinuousOn f D) (hx : IsSol f D x) (hper : Function.Periodic x 2) :
    ∀ t : ℝ, ∫ s in (t - 2)..t, f (x s) = 0 := by
  let H : ℝ → ℝ := fun u ↦ ∫ s in (u - 2)..u, f (x s)
  have hg : Continuous (fun s ↦ f (x s)) := hf.comp_continuous hx.continuous hx.mem_domain
  have hH_const : ∀ u v : ℝ, H u = H v := by
    have hH_deriv : ∀ u : ℝ, HasDerivAt H 0 u := by
      intro u
      have hd_right : HasDerivAt (fun w ↦ ∫ s in (0 : ℝ)..w, f (x s)) (f (x u)) u :=
        intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
          (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
      have hd_left : HasDerivAt (fun w ↦ ∫ s in (0 : ℝ)..(w - 2), f (x s)) (f (x (u - 2))) u := by
        have hd_base : HasDerivAt (fun w ↦ ∫ s in (0 : ℝ)..w, f (x s)) (f (x (u - 2))) (u - 2) :=
          intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
            (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
        simpa only [Function.comp_def, mul_one] using
          hd_base.comp u ((hasDerivAt_id' u).sub_const 2)
      have hfun : (fun w ↦ (∫ s in (0 : ℝ)..w, f (x s)) - ∫ s in (0 : ℝ)..(w - 2), f (x s)) = H :=
        funext fun w ↦ intervalIntegral.integral_interval_sub_left
          (hg.intervalIntegrable 0 w) (hg.intervalIntegrable 0 (w - 2))
      have hsub := hd_right.fun_sub hd_left
      rw [hfun] at hsub
      have hper_eq : f (x u) - f (x (u - 2)) = 0 := by
        rw [(periodic_iff_forall_sub_eq x 2).mp hper u, sub_self]
      simpa only [hper_eq] using hsub
    exact is_const_of_deriv_eq_zero (fun u ↦ (hH_deriv u).differentiableAt)
      (fun u ↦ (hH_deriv u).deriv)
  intro t
  let F : ℝ → ℝ := fun u ↦ x u + x (u - 1) + H t * u
  have hF_deriv : ∀ u : ℝ, HasDerivAt F 0 u := by
    intro u
    have hadd := isSol_add_sub_one_hasDerivAt hf hx u
    have hlin : HasDerivAt (fun w ↦ H t * w) (H t) u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul (H t)
    have hsum := hadd.add hlin
    have hHu : H u = H t := hH_const u t
    change HasDerivAt F (-H u + H t) u at hsum
    have hzero : -H u + H t = 0 := by linarith
    simpa only [hzero] using hsum
  have hF20 : F 2 = F 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hF_deriv u).differentiableAt)
      (fun u ↦ (hF_deriv u).deriv) 2 0
  have hx2 : x 2 = x 0 := by simpa only [zero_add] using hper 0
  have hx1 : x (2 - 1) = x (0 - 1) := by
    have harg : (2 : ℝ) - 1 = (0 - 1) + 2 := by ring
    rw [harg]
    exact hper (0 - 1)
  dsimp only [F] at hF20
  rw [hx2, hx1] at hF20
  linarith

/-- Any `2`-periodic distributed DDE solution `x` with `f` continuous on `D` satisfies
`x t + x (t - 1) = c` for a constant `c : ℝ`. -/
theorem isSol_add_sub_one_eq_const_of_periodic_two {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hf : ContinuousOn f D) (hx : IsSol f D x) (hper : Function.Periodic x 2) :
    ∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c := by
  have hderiv0 : ∀ t : ℝ, HasDerivAt (fun u ↦ x u + x (u - 1)) 0 t := by
    intro t
    have hadd := isSol_add_sub_one_hasDerivAt hf hx t
    rw [integral_two_eq_zero_of_isSol_periodic_two hf hx hper t, neg_zero] at hadd
    exact hadd
  refine ⟨x 0 + x (0 - 1), fun t ↦ ?_⟩
  exact is_const_of_deriv_eq_zero (fun u ↦ (hderiv0 u).differentiableAt)
    (fun u ↦ (hderiv0 u).deriv) t 0

/-- Equivalence between symmetry, constant unit-delay sum `x t + x (t - 1) = c`, and
`2`-periodicity for a distributed DDE solution `x` when `f` is locally Lipschitz on `D`. -/
theorem prop_per2_tfae {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hLip : LocallyLipschitzOn D f) (hx : IsSol f D x) :
    List.TFAE
      [∃ t₀ : ℝ, ∀ t : ℝ, x (t₀ + t) = x (t₀ - t),
       ∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c,
       Function.Periodic x 2] := by
  tfae_have 1 → 2 := isSol_add_sub_one_eq_const_of_even hx
  tfae_have 2 → 3 := fun ⟨_, hc⟩ ↦ periodic_two_of_add_shift_eq_const hc
  tfae_have 3 → 2 := isSol_add_sub_one_eq_const_of_periodic_two hLip.continuousOn hx
  tfae_have 2 → 1 := isSol_even_of_add_sub_one_eq_const hLip hx
  tfae_finish

/-- Shared uniqueness engine for separable planar ODEs `(x', y') = (-g(y), h(x))` when `g` is
locally Lipschitz on `ℝ` and `h` is locally Lipschitz on a subset `S ⊆ ℝ` containing `x₁` and
`x₂`. -/
private lemma planar_eq_of_eq_at_genSep {g h : ℝ → ℝ} {S : Set ℝ} {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    {t₀ : ℝ} (hg : LocallyLipschitzOn Set.univ g) (hh : LocallyLipschitzOn S h)
    (hx₁ : Continuous x₁) (hy₁ : Continuous y₁)
    (hx₂ : Continuous x₂) (hy₂ : Continuous y₂)
    (h₁ : ∀ t : ℝ, x₁ t ∈ S ∧ HasDerivAt (fun s ↦ (x₁ s, y₁ s)) (-g (y₁ t), h (x₁ t)) t)
    (h₂ : ∀ t : ℝ, x₂ t ∈ S ∧ HasDerivAt (fun s ↦ (x₂ s, y₂ s)) (-g (y₂ t), h (x₂ t)) t)
    (hx₀ : x₁ t₀ = x₂ t₀) (hy₀ : y₁ t₀ = y₂ t₀) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  let z₁ : ℝ → ℝ × ℝ := fun t ↦ (x₁ t, y₁ t)
  let z₂ : ℝ → ℝ × ℝ := fun t ↦ (x₂ t, y₂ t)
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p ↦ (-g p.2, h p.1)
  let A : Set ℝ := {t : ℝ | z₁ t = z₂ t}
  have hz₁_cont : Continuous z₁ := hx₁.prodMk hy₁
  have hz₂_cont : Continuous z₂ := hx₂.prodMk hy₂
  have hA_closed : IsClosed A := isClosed_eq hz₁_cont hz₂_cont
  have hA_open : IsOpen A := by
    rw [isOpen_iff_eventually]
    intro t₁ ht₁
    have hz₁₂ : z₁ t₁ = z₂ t₁ := ht₁
    have hx₁₂ : x₁ t₁ = x₂ t₁ := congrArg Prod.fst hz₁₂
    have hy₁₂ : y₁ t₁ = y₂ t₁ := congrArg Prod.snd hz₁₂
    obtain ⟨Kₓ, Uₓ, hUₓ_nhds, hhLip⟩ := hh (h₁ t₁).1
    obtain ⟨Vₓ, hVₓ_open, ht₁Vₓ, hVₓUₓ⟩ := mem_nhdsWithin.mp hUₓ_nhds
    obtain ⟨Kᵧ, Uᵧ, hUᵧ_nhds, hgLip⟩ := hg (Set.mem_univ (y₁ t₁))
    obtain ⟨Vᵧ, hVᵧ_open, ht₁Vᵧ, hVᵧUᵧ⟩ := mem_nhdsWithin.mp hUᵧ_nhds
    have hV₁ : ∀ᶠ t in 𝓝 t₁, x₁ t ∈ Vₓ :=
      hx₁.continuousAt.eventually_mem (hVₓ_open.mem_nhds ht₁Vₓ)
    have hV₂ : ∀ᶠ t in 𝓝 t₁, x₂ t ∈ Vₓ :=
      hx₂.continuousAt.eventually_mem (hVₓ_open.mem_nhds (hx₁₂ ▸ ht₁Vₓ))
    have hW₁ : ∀ᶠ t in 𝓝 t₁, y₁ t ∈ Vᵧ :=
      hy₁.continuousAt.eventually_mem (hVᵧ_open.mem_nhds ht₁Vᵧ)
    have hW₂ : ∀ᶠ t in 𝓝 t₁, y₂ t ∈ Vᵧ :=
      hy₂.continuousAt.eventually_mem (hVᵧ_open.mem_nhds (hy₁₂ ▸ ht₁Vᵧ))
    have hLip_prod : LipschitzOnWith (max Kᵧ Kₓ) (v t₁) ((Vₓ ∩ S) ×ˢ Vᵧ) := by
      intro p hp q hq
      have hhp : edist (h p.1) (h q.1) ≤ Kₓ * edist p.1 q.1 :=
        hhLip (hVₓUₓ ⟨hp.1.1, hp.1.2⟩) (hVₓUₓ ⟨hq.1.1, hq.1.2⟩)
      have hgp : edist (-g p.2) (-g q.2) ≤ Kᵧ * edist p.2 q.2 := by
        simpa only [edist_neg_neg] using
          hgLip (hVᵧUᵧ ⟨hp.2, Set.mem_univ _⟩) (hVᵧUᵧ ⟨hq.2, Set.mem_univ _⟩)
      rw [Prod.edist_eq, Prod.edist_eq]
      refine max_le (hgp.trans ?_) (hhp.trans ?_)
      · exact mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_left Kᵧ Kₓ)) (le_max_right _ _)
      · exact mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_right Kᵧ Kₓ)) (le_max_left _ _)
    have huniq : z₁ =ᶠ[𝓝 t₁] z₂ := by
      refine ODE_solution_unique_of_eventually (K := max Kᵧ Kₓ)
        (v := v) (s := fun _ ↦ (Vₓ ∩ S) ×ˢ Vᵧ) ?_ ?_ ?_ hz₁₂
      · exact Eventually.of_forall fun _ ↦ hLip_prod
      · filter_upwards [hV₁, hW₁] with t ht hw
        exact ⟨(h₁ t).2, ⟨ht, (h₁ t).1⟩, hw⟩
      · filter_upwards [hV₂, hW₂] with t ht hw
        exact ⟨(h₂ t).2, ⟨ht, (h₂ t).1⟩, hw⟩
    exact huniq.mono fun _ ht ↦ ht
  have hA_clopen : IsClopen A := ⟨hA_closed, hA_open⟩
  have hA_ne : A.Nonempty := ⟨t₀, Prod.ext hx₀ hy₀⟩
  have hA_univ : A = Set.univ := hA_clopen.eq_univ hA_ne
  refine ⟨funext fun t ↦ ?_, funext fun t ↦ ?_⟩
  · have ht : z₁ t = z₂ t := by change t ∈ A; rw [hA_univ]; exact Set.mem_univ t
    exact congrArg Prod.fst ht
  · have ht : z₁ t = z₂ t := by change t ∈ A; rw [hA_univ]; exact Set.mem_univ t
    exact congrArg Prod.snd ht

/-- Global uniqueness for `Papers.arxiv_2207_13615.IsGenSepHamSol` when `f` is locally
Lipschitz on `D` and `g` is locally Lipschitz on `ℝ`. -/
theorem IsGenSepHamSol.eq_of_eq_at {f g : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    {t₀ : ℝ} (hf : LocallyLipschitzOn D f) (hg : LocallyLipschitzOn Set.univ g)
    (h₁ : IsGenSepHamSol f g D c x₁ y₁) (h₂ : IsGenSepHamSol f g D c x₂ y₂)
    (hx₀ : x₁ t₀ = x₂ t₀) (hy₀ : y₁ t₀ = y₂ t₀) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  let S : Set ℝ := D ∩ (fun x ↦ c - x) ⁻¹' D
  have h_lip : LocallyLipschitzOn S (fun x ↦ f x - f (c - x)) := by
    intro x hx
    obtain ⟨K₁, U₁, hU₁, hLip₁⟩ := hf hx.1
    obtain ⟨K₂, U₂, hU₂, hLip₂⟩ := hf hx.2
    obtain ⟨V₁, hV₁_open, hxV₁, hV₁U₁⟩ := mem_nhdsWithin.mp hU₁
    obtain ⟨V₂, hV₂_open, hcxV₂, hV₂U₂⟩ := mem_nhdsWithin.mp hU₂
    let V : Set ℝ := V₁ ∩ (fun z ↦ c - z) ⁻¹' V₂
    have hV_open : IsOpen V :=
      hV₁_open.inter (hV₂_open.preimage (continuous_const.sub continuous_id))
    have hxV : x ∈ V := ⟨hxV₁, hcxV₂⟩
    refine ⟨K₁ + K₂, S ∩ V, inter_mem_nhdsWithin S (hV_open.mem_nhds hxV),
      fun a ha b hb ↦ ?_⟩
    have ha₁ : a ∈ U₁ := hV₁U₁ ⟨ha.2.1, ha.1.1⟩
    have hb₁ : b ∈ U₁ := hV₁U₁ ⟨hb.2.1, hb.1.1⟩
    have ha₂ : c - a ∈ U₂ := hV₂U₂ ⟨ha.2.2, ha.1.2⟩
    have hb₂ : c - b ∈ U₂ := hV₂U₂ ⟨hb.2.2, hb.1.2⟩
    have h1 : edist (f a) (f b) ≤ K₁ * edist a b := hLip₁ ha₁ hb₁
    have h2 : edist (f (c - a)) (f (c - b)) ≤ K₂ * edist a b := by
      simpa only [edist_sub_left] using hLip₂ ha₂ hb₂
    calc
      edist (f a - f (c - a)) (f b - f (c - b))
          ≤ edist (f a - f (c - a)) (f b - f (c - a)) +
            edist (f b - f (c - a)) (f b - f (c - b)) := edist_triangle _ _ _
      _ = edist (f a) (f b) + edist (f (c - a)) (f (c - b)) := by
            rw [edist_sub_right, edist_sub_left]
      _ ≤ K₁ * edist a b + K₂ * edist a b := add_le_add h1 h2
      _ = ↑(K₁ + K₂) * edist a b := by rw [ENNReal.coe_add, add_mul]
  refine planar_eq_of_eq_at_genSep hg h_lip h₁.continuous_fst h₁.continuous_snd h₂.continuous_fst
    h₂.continuous_snd ?_ ?_ hx₀ hy₀
  · intro t
    exact ⟨⟨h₁.mem_domain t, h₁.sub_mem_domain t⟩,
      (h₁.hasDerivAt_fst t).prodMk (h₁.hasDerivAt_snd t)⟩
  · intro t
    exact ⟨⟨h₂.mem_domain t, h₂.sub_mem_domain t⟩,
      (h₂.hasDerivAt_fst t).prodMk (h₂.hasDerivAt_snd t)⟩

/-- If a general distributed DDE solution `x` with odd `g` is symmetric about some `t₀ : ℝ`, then
`x t + x (t - 1)` is constant across all `t : ℝ`. -/
theorem isDDESol_add_sub_one_eq_const_of_even {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hg_odd : ∀ u : ℝ, g (-u) = -g u) (hx : IsDDESol f g D x)
    (heven : ∃ t₀ : ℝ, ∀ t : ℝ, x (t₀ + t) = x (t₀ - t)) :
    ∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c := by
  obtain ⟨t₀, ht₀⟩ := heven
  let z : ℝ → ℝ := fun t ↦ x (t₀ + t)
  have hz_sol : IsDDESol f g D z := by
    simpa only [z, add_comm t₀] using hx.shift t₀
  have hz_even : ∀ t : ℝ, z (-t) = z t := fun t ↦ by
    simpa only [z, sub_eq_add_neg] using (ht₀ t).symm
  have hz_add_deriv : ∀ t : ℝ, HasDerivAt (fun u ↦ z u + z (u - 1)) 0 t := by
    intro t
    have h1 : HasDerivAt z (g (-∫ s in (0 : ℝ)..1, f (z (t - s)))) t := by
      simpa only [hg_odd] using hz_sol.hasDerivAt t
    have h2 : HasDerivAt (fun u ↦ z (u - 1)) (g (∫ s in (0 : ℝ)..1, f (z (t - s)))) t := by
      have hneg_d : HasDerivAt (fun u ↦ z (-u))
          ((-g (∫ s in (0 : ℝ)..1, f (z (-(t - 1) - s)))) * (-1)) (t - 1) :=
        (hz_sol.hasDerivAt (-(t - 1))).comp (t - 1) (hasDerivAt_neg (t - 1))
      have hz_fun : (fun u ↦ z (-u)) = z := funext hz_even
      rw [hz_fun] at hneg_d
      have hcomp : HasDerivAt (fun u ↦ z (u - 1))
          ((-g (∫ s in (0 : ℝ)..1, f (z (-(t - 1) - s)))) * (-1)) t := by
        simpa only [Function.comp_def, mul_one] using
          hneg_d.comp t ((hasDerivAt_id' t).sub_const 1)
      have hInt : (∫ s in (0 : ℝ)..1, f (z (-(t - 1) - s))) =
          ∫ s in (0 : ℝ)..1, f (z (t - s)) := by
        have hcongr : (∫ s in (0 : ℝ)..1, f (z (-(t - 1) - s))) =
            ∫ s in (0 : ℝ)..1, f (z (t - 1 + s)) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have harg : -(t - 1) - s = -(t - 1 + s) := by ring
          rw [harg, hz_even]
        have hsub : (∫ s in (0 : ℝ)..1, f (z (t - 1 + s))) =
            ∫ s in (0 : ℝ)..1, f (z (t - s)) := by
          have h := intervalIntegral.integral_comp_sub_left (fun r ↦ f (z (t - 1 + r))) 1
            (a := (0 : ℝ)) (b := 1)
          simp only [sub_zero, sub_self] at h
          rw [← h]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have harg : t - 1 + (1 - s) = t - s := by ring
          rw [harg]
        rw [hcongr, hsub]
      have hval : (-g (∫ s in (0 : ℝ)..1, f (z (-(t - 1) - s)))) * (-1) =
          g (∫ s in (0 : ℝ)..1, f (z (t - s))) := by
        rw [hInt]
        ring
      simpa only [hval] using hcomp
    have hsum := h1.fun_add h2
    have hzero : g (-∫ s in (0 : ℝ)..1, f (z (t - s))) +
        g (∫ s in (0 : ℝ)..1, f (z (t - s))) = 0 := by
      rw [hg_odd]
      ring
    simpa only [hzero] using hsum
  have hconst : ∀ t : ℝ, z t + z (t - 1) = z 0 + z (0 - 1) := fun t ↦
    is_const_of_deriv_eq_zero (fun u ↦ (hz_add_deriv u).differentiableAt)
      (fun u ↦ (hz_add_deriv u).deriv) t 0
  refine ⟨z 0 + z (0 - 1), fun t ↦ ?_⟩
  have ht := hconst (t - t₀)
  have ha1 : t₀ + (t - t₀) = t := by ring
  have ha2 : t₀ + (t - t₀ - 1) = t - 1 := by ring
  simpa only [z, ha1, ha2] using ht

/-- Under local Lipschitz regularity of `f` on `D`, `OddSignCond g Set.univ`, and local Lipschitz
regularity of `g` on `ℝ`, if a general distributed DDE solution `x` satisfies `x t + x (t - 1) = c`
everywhere, then `x` is symmetric about some `t₀ : ℝ`. -/
theorem isDDESol_even_of_add_sub_one_eq_const {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hf_lip : LocallyLipschitzOn D f) (hg : OddSignCond g Set.univ)
    (hg_lip : LocallyLipschitzOn Set.univ g) (hx : IsDDESol f g D x)
    (hadd : ∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c) :
    ∃ t₀ : ℝ, ∀ t : ℝ, x (t₀ + t) = x (t₀ - t) := by
  obtain ⟨c, hc⟩ := hadd
  have hf_cont : ContinuousOn f D := hf_lip.continuousOn
  let y : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, f (x (t - s))
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (f (x t) - f (c - x t)) t := by
    intro t
    have hfx : Continuous (fun s ↦ f (x s)) := hf_cont.comp_continuous hx.continuous hx.mem_domain
    have hd := hasDerivAt_unit_delay_of_continuous hfx t
    have hsub : x (t - 1) = c - x t := by linarith [hc t]
    simpa only [y, hsub] using hd
  have hgen : IsGenSepHamSol f g D c x y := by
    intro t
    have hsub_mem : c - x t ∈ D := by
      have hsub : c - x t = x (t - 1) := by linarith [hc t]
      rw [hsub]
      exact hx.mem_domain (t - 1)
    exact ⟨hx.mem_domain t, hsub_mem, hx.hasDerivAt t, hy_deriv t⟩
  have hper : Function.Periodic x 2 := periodic_two_of_add_shift_eq_const hc
  obtain ⟨t₀, _, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_two⟩ hx.continuous.continuousOn
  have ht₀_global : IsMaxOn x Set.univ t₀ := by
    intro t _
    let k : ℤ := ⌊t / 2⌋
    let s : ℝ := t - k * 2
    have hdiv : 0 ≤ t / 2 - k ∧ t / 2 - k < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    have hxs : x t = x s := (hper.sub_int_mul_eq k).symm
    change x t ≤ x t₀
    rw [hxs]
    exact ht₀_max hs_mem
  have hy₀ : y t₀ = 0 := by
    have hderiv0 : deriv x t₀ = 0 := (ht₀_global.isLocalMax Filter.univ_mem).deriv_eq_zero
    have hderiv : deriv x t₀ = -g (y t₀) := (hx.hasDerivAt t₀).deriv
    have hg0 : g (y t₀) = 0 := by linarith
    exact (hg.eq_zero_iff (Set.mem_univ (y t₀))).mp hg0
  let x₁ : ℝ → ℝ := fun t ↦ x (t₀ + t)
  let y₁ : ℝ → ℝ := fun t ↦ y (t₀ + t)
  let x₂ : ℝ → ℝ := fun t ↦ x (t₀ - t)
  let y₂ : ℝ → ℝ := fun t ↦ -y (t₀ - t)
  have h₁ : IsGenSepHamSol f g D c x₁ y₁ := by
    simpa only [x₁, y₁, add_comm t₀] using hgen.shift t₀
  have h₂ : IsGenSepHamSol f g D c x₂ y₂ := by
    simpa only [x₂, y₂, add_comm t₀, sub_eq_add_neg] using (hgen.shift t₀).rev_snd_neg hg
  have hx_eq := (IsGenSepHamSol.eq_of_eq_at hf_lip hg_lip h₁ h₂ (t₀ := 0)
    (by simp only [x₁, x₂, add_zero, sub_zero])
    (by simp only [y₁, y₂, add_zero, sub_zero, hy₀, neg_zero])).1
  exact ⟨t₀, fun t ↦ congrFun hx_eq t⟩

/-- Characterization of symmetry and constant unit-delay sum `x t + x (t - 1) = c` for a general
distributed DDE solution `x` (`\label{prop:per2}` in Section 2). -/
theorem prop_per2_dde_iff {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hf_lip : LocallyLipschitzOn D f) (hg : OddSignCond g Set.univ)
    (hg_lip : LocallyLipschitzOn Set.univ g) (hx : IsDDESol f g D x) :
    ((∃ t₀ : ℝ, ∀ t : ℝ, x (t₀ + t) = x (t₀ - t)) ↔
        (∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c)) ∧
      ((∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c) → Function.Periodic x 2) :=
  ⟨⟨isDDESol_add_sub_one_eq_const_of_even (fun u ↦ hg.odd (Set.mem_univ u)) hx,
      isDDESol_even_of_add_sub_one_eq_const hf_lip hg hg_lip hx⟩,
    fun ⟨_, hc⟩ ↦ periodic_two_of_add_shift_eq_const hc⟩

/-! ### 2. Zero-Integral Invariant and Odd-Harmonic Rescalings (Section 2) -/

/-- For a distributed DDE solution `x` (`g = id`) with `f` continuous on `D` satisfying
`x t + x (t - 1) = c` everywhere, the integral `∫ s in 0..2, f (x (t - s))` vanishes identically. -/
theorem lem_inv {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hf : ContinuousOn f D) (hx : IsSol f D x)
    (hc : ∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c) :
    ∀ t : ℝ, ∫ s in (0 : ℝ)..2, f (x (t - s)) = 0 := by
  obtain ⟨c, hc⟩ := hc
  intro t
  have hadd := isSol_add_sub_one_hasDerivAt hf hx t
  have hfun : (fun u ↦ x u + x (u - 1)) = fun _ ↦ c := funext hc
  rw [hfun] at hadd
  have hzero : -∫ s in (t - 2)..t, f (x s) = 0 := hadd.unique (hasDerivAt_const t c)
  have hint : (∫ s in (0 : ℝ)..2, f (x (t - s))) = ∫ u in (t - 2)..t, f (x u) := by
    simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun u ↦ f (x u)) t (a := (0 : ℝ)) (b := 2)
  rw [hint]
  linarith

/-- A `2`-periodic distributed DDE solution `x` generates a family of periodic solutions
`t ↦ x ((2 * n - 1) * t)` of period `2 / (2 * n - 1)` to the parametric distributed DDE with
parameter `(2 * n - 1) ^ 2` for every `n ≥ 1`. -/
theorem isParamSol_odd_rescaling {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hf : ContinuousOn f D) (hx : IsSol f D x) (hper : Function.Periodic x 2) :
    ∀ n : ℕ, 1 ≤ n →
      IsParamSol ((2 * (n : ℝ) - 1) ^ 2) f D (fun t ↦ x ((2 * (n : ℝ) - 1) * t)) ∧
        Function.Periodic (fun t ↦ x ((2 * (n : ℝ) - 1) * t)) (2 / (2 * (n : ℝ) - 1)) := by
  intro n hn
  let α : ℝ := 2 * (n : ℝ) - 1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_ne : α ≠ 0 := hα_pos.ne'
  refine ⟨fun t ↦ ⟨hx.mem_domain (α * t), ?_⟩, ?_⟩
  · have hlin : HasDerivAt (fun u : ℝ ↦ α * u) α t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul α
    have hd := (hx.hasDerivAt (α * t)).comp t hlin
    have hα_eq : α = 1 + 2 * ((n - 1 : ℕ) : ℝ) := by
      have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      dsimp only [α]
      rw [hn_cast]
      ring
    have hind : ∀ k : ℕ, (∫ s in (0 : ℝ)..(1 + 2 * (k : ℝ)), f (x (α * t - s))) =
        ∫ s in (0 : ℝ)..1, f (x (α * t - s)) := by
      have hg : Continuous (fun s ↦ f (x (α * t - s))) :=
        hf.comp_continuous (hx.continuous.comp (continuous_const.sub continuous_id))
          fun s ↦ hx.mem_domain (α * t - s)
      intro k
      induction k with
      | zero => simp only [Nat.cast_zero, mul_zero, add_zero]
      | succ k ih =>
        have hk : 1 + 2 * ((k + 1 : ℕ) : ℝ) = (1 + 2 * (k : ℝ)) + 2 := by push_cast; ring
        rw [hk, ← intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _), ih]
        have hzero :
            (∫ s in (1 + 2 * (k : ℝ))..((1 + 2 * (k : ℝ)) + 2), f (x (α * t - s))) = 0 := by
          have hsub := intervalIntegral.integral_comp_sub_left (fun r ↦ f (x r)) (α * t)
            (a := 1 + 2 * (k : ℝ)) (b := (1 + 2 * (k : ℝ)) + 2)
          have harg : α * t - ((1 + 2 * (k : ℝ)) + 2) = (α * t - (1 + 2 * (k : ℝ))) - 2 := by ring
          rw [hsub, harg, integral_two_eq_zero_of_isSol_periodic_two hf hx hper]
        rw [hzero, add_zero]
    have hmul_int : α * ∫ s in (0 : ℝ)..1, f (x (α * (t - s))) =
        ∫ s in (0 : ℝ)..α, f (x (α * t - s)) := by
      have hcongr : (∫ s in (0 : ℝ)..1, f (x (α * (t - s)))) =
          ∫ s in (0 : ℝ)..1, f (x (α * t - α * s)) :=
        intervalIntegral.integral_congr fun s _ ↦ by
          have harg : α * (t - s) = α * t - α * s := by ring
          rw [harg]
      rw [hcongr]
      simpa only [smul_eq_mul, mul_zero, mul_one] using
        intervalIntegral.smul_integral_comp_mul_left (fun r ↦ f (x (α * t - r))) α
          (a := (0 : ℝ)) (b := 1)
    have hchain : (-∫ s in (0 : ℝ)..1, f (x (α * t - s))) * α =
        -(α ^ 2) * ∫ s in (0 : ℝ)..1, f (x (α * (t - s))) := by
      have h1 : (∫ s in (0 : ℝ)..1, f (x (α * t - s))) = ∫ s in (0 : ℝ)..α, f (x (α * t - s)) := by
        calc
          (∫ s in (0 : ℝ)..1, f (x (α * t - s)))
              = ∫ s in (0 : ℝ)..(1 + 2 * ((n - 1 : ℕ) : ℝ)), f (x (α * t - s)) :=
                (hind (n - 1)).symm
          _ = ∫ s in (0 : ℝ)..α, f (x (α * t - s)) := by rw [← hα_eq]
      rw [h1, ← hmul_int]
      ring
    simpa only [Function.comp_def, hchain] using hd
  · refine (periodic_comp_mul_iff x hα_ne (2 / α)).mpr ?_
    rwa [mul_div_cancel₀ _ hα_ne]

/-- Any distributed DDE solution `x` (`g = id`) with `f` continuous on `D` satisfying
`x t + x (t - 1) = c` generates a family of periodic solutions `t ↦ x ((2 * n - 1) * t)` of period
`2 / (2 * n - 1)` to the parametric distributed DDE with parameter `(2 * n - 1) ^ 2` for every
`n ≥ 1`. -/
theorem prop_odd_rescaling_of_add_sub_one_eq_const {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hf : ContinuousOn f D) (hx : IsSol f D x)
    (hc : ∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c) :
    ∀ n : ℕ, 1 ≤ n →
      IsParamSol ((2 * (n : ℝ) - 1) ^ 2) f D (fun t ↦ x ((2 * (n : ℝ) - 1) * t)) ∧
        Function.Periodic (fun t ↦ x ((2 * (n : ℝ) - 1) * t)) (2 / (2 * (n : ℝ) - 1)) := by
  obtain ⟨_, hc'⟩ := hc
  exact isParamSol_odd_rescaling hf hx (periodic_two_of_add_shift_eq_const hc')

/-- If `x` has minimal positive period `2`, then `t ↦ x ((2 * n - 1) * t)` has minimal positive
period `2 / (2 * n - 1)` for every `n ≥ 1`. -/
theorem isLeast_periodic_odd_rescaling {x : ℝ → ℝ}
    (hx : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p} 2) :
    ∀ n : ℕ, 1 ≤ n →
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ x ((2 * (n : ℝ) - 1) * t)) p}
        (2 / (2 * (n : ℝ) - 1)) := by
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact isLeast_periodic_comp_mul hx (by linarith : 0 < 2 * (n : ℝ) - 1)

/-- For any `2`-periodic function `x : ℝ → ℝ` and any `n ≥ 2`, the odd-harmonic rescaling
`t ↦ x ((2 * n - 1) * t)` is still `2`-periodic, yet `2` is not its minimal positive period
because `2 / (2 * n - 1)` is a strictly smaller positive period (Section 2, `main.tex:288-294`). -/
theorem not_isLeast_periodic_two_of_odd_rescaling {x : ℝ → ℝ}
    (hper : Function.Periodic x 2) {n : ℕ} (hn : 2 ≤ n) :
    Function.Periodic (fun t ↦ x ((2 * (n : ℝ) - 1) * t)) 2 ∧
      ¬ IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ x ((2 * (n : ℝ) - 1) * t)) p} 2 := by
  let α : ℝ := 2 * (n : ℝ) - 1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hα_gt_one : 1 < α := by dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hper_small : Function.Periodic (fun t ↦ x (α * t)) (2 / α) := by
    refine (periodic_comp_mul_iff x hα_ne (2 / α)).mpr ?_
    rwa [mul_div_cancel₀ _ hα_ne]
  have hper_two : Function.Periodic (fun t ↦ x (α * t)) 2 := by
    refine (periodic_comp_mul_iff x hα_ne 2).mpr ?_
    have hmul : α * 2 = ((2 * n - 1 : ℕ) : ℝ) * 2 := by
      have hn1 : 1 ≤ 2 * n := by omega
      dsimp only [α]
      rw [Nat.cast_sub hn1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hmul]
    simpa only [nsmul_eq_mul] using hper.nat_mul (2 * n - 1)
  refine ⟨hper_two, fun hleast ↦ ?_⟩
  have hle : 2 ≤ 2 / α := hleast.2 ⟨div_pos zero_lt_two hα_pos, hper_small⟩
  have hlt : 2 / α < 2 := (div_lt_iff₀ hα_pos).mpr (by linarith)
  linarith

/-! ### 3. Equivalence Between SSPS and Hamiltonian Periodic Orbits (Section 3) -/

/-- Any Special Symmetric Periodic Solution `x` of the general distributed DDE yields a
`2`-periodic solution `(x t, ∫ s in 0..1, f (x (t - s)))` with minimal positive period `2` for
the separable planar Hamiltonian ODE system under `Papers.arxiv_2207_13615.OddSignCond` and
`ContinuousOn f D` (`\label{Thm:iff}` (1)). -/
theorem isSepHamSol_of_isDDESSPS {f g : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) (hx : IsDDESSPS f g D x) :
    IsSepHamSol f g D x (fun t ↦ ∫ s in (0 : ℝ)..1, f (x (t - s))) ∧
      IsLeast {p : ℝ | 0 < p ∧
        Function.Periodic (fun t ↦ (x t, ∫ s in (0 : ℝ)..1, f (x (t - s)))) p} 2 := by
  let y : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, f (x (t - s))
  refine ⟨fun t ↦ ⟨hx.mem_domain t, hx.isDDESol.hasDerivAt t, ?_⟩, ?_⟩
  · have hfx : Continuous (fun s ↦ f (x s)) :=
      hf_cont.comp_continuous hx.continuous hx.mem_domain
    have hd := hasDerivAt_unit_delay_of_continuous hfx t
    have hodd : f (x t) - f (x (t - 1)) = 2 * f (x t) := by
      rw [hx.sub_one_eq_neg t, hf.odd (hx.mem_domain t)]
      ring
    simpa only [y, hodd] using hd
  · refine ⟨⟨zero_lt_two, fun t ↦ Prod.ext (hx.periodic_two t) ?_⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have harg : t + 2 - s = (t - s) + 2 := by ring
      rw [harg, hx.periodic_two (t - s)]
    · exact hx.isLeast_periodic.2 ⟨hp, fun t ↦ congrArg Prod.fst (hper t)⟩

/-- Any solution `(x, y)` of the separable planar Hamiltonian ODE system with minimal positive
period `2` under `Papers.arxiv_2207_13615.OddSignCond` and continuity of `f` and `g` (without
local Lipschitz regularity) has first component `x` being a Special Symmetric Periodic Solution of
the general distributed DDE (`\label{Thm:iff}` (2)). -/
theorem isDDESSPS_of_isSepHamSol {f g : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (h : IsSepHamSol f g D x y)
    (hT : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} 2) :
    IsDDESSPS f g D x := by
  have hanti := h.half_period_antiperiodic hf hf_cont hg hg_cont hT
  have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
  rw [hdiv] at hanti
  have hx_sub1 : ∀ t : ℝ, x (t - 1) = -x t := fun t ↦ by
    have ht := (hanti (t - 1)).1
    rw [sub_add_cancel] at ht
    linarith
  let Y : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, f (x (t - s))
  have hY_deriv : ∀ t : ℝ, HasDerivAt Y (2 * f (x t)) t := by
    intro t
    have hfx : Continuous (fun s ↦ f (x s)) :=
      hf_cont.comp_continuous h.continuous_fst h.mem_domain
    have hd := hasDerivAt_unit_delay_of_continuous hfx t
    have hodd : f (x t) - f (x (t - 1)) = 2 * f (x t) := by
      rw [hx_sub1 t, hf.odd (h.mem_domain t)]
      ring
    simpa only [Y, hodd] using hd
  have hdiff_deriv : ∀ t : ℝ, HasDerivAt (fun u ↦ y u - Y u) 0 t := fun t ↦ by
    simpa only [sub_self] using (h.hasDerivAt_snd t).fun_sub (hY_deriv t)
  have hconst : ∀ t : ℝ, y t - Y t = y 0 - Y 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun u ↦ (hdiff_deriv u).differentiableAt)
      (fun u ↦ (hdiff_deriv u).deriv) t 0
  have hY_anti : Y 1 = -Y 0 := by
    have hcongr : (∫ s in (0 : ℝ)..1, f (x (1 - s))) = ∫ s in (0 : ℝ)..1, (-f (x (0 - s))) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have harg : (1 : ℝ) - s = (0 - s) + 1 := by ring
      rw [harg, (hanti (0 - s)).1, hf.odd (h.mem_domain (0 - s))]
    dsimp only [Y]
    rw [hcongr, intervalIntegral.integral_neg]
  have hy_anti : y 1 = -y 0 := by
    simpa only [zero_add] using (hanti 0).2
  have hC : y 0 - Y 0 = 0 := by
    have h1 := hconst 1
    rw [hY_anti, hy_anti] at h1
    linarith
  have hy_eq : ∀ t : ℝ, y t = Y t := fun t ↦ by
    linarith [hconst t, hC]
  refine ⟨fun t ↦ ⟨h.mem_domain t, ?_⟩,
    (isLeast_periodic_pair_iff_fst_of_isSepHamSol hf_cont hf.isOpen hf.convex hf.zero_mem
      hg hg_cont h 2).mp hT, fun t ↦ ?_⟩
  · simpa only [hy_eq t] using h.hasDerivAt_fst t
  · linarith [hx_sub1 t]

/-- Existence of an SSPS for the general distributed DDE is equivalent to existence of a
`2`-periodic closed orbit of minimal positive period `2` for the separable planar Hamiltonian ODE
system under `Papers.arxiv_2207_13615.OddSignCond` and continuity of `f` and `g` (without local
Lipschitz regularity; `\label{Thm:iff}`). -/
theorem exists_isDDESSPS_iff_exists_isSepHamSol {f g : ℝ → ℝ} {D : Set ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g) :
    (∃ x : ℝ → ℝ, IsDDESSPS f g D x) ↔
      ∃ x y : ℝ → ℝ, IsSepHamSol f g D x y ∧
        IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} 2 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun t ↦ ∫ s in (0 : ℝ)..1, f (x (t - s)), isSepHamSol_of_isDDESSPS hf hf_cont hx⟩
  · rintro ⟨x, y, h, hT⟩
    exact ⟨x, isDDESSPS_of_isSepHamSol hf hf_cont hg hg_cont h hT⟩

/-- Any Special Symmetric Periodic Solution `x` of the distributed DDE (`g = id`) yields a
`2`-periodic solution `(x t, ∫ s in 0..1, f (x (t - s)))` with minimal positive period `2` for
the planar Hamiltonian ODE system under `Papers.arxiv_2207_13615.OddSignCond` and
`ContinuousOn f D`. -/
theorem isHamSol_of_isSSPS {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) (hx : IsSSPS f D x) :
    IsHamSol f D x (fun t ↦ ∫ s in (0 : ℝ)..1, f (x (t - s))) ∧
      IsLeast {p : ℝ | 0 < p ∧
        Function.Periodic (fun t ↦ (x t, ∫ s in (0 : ℝ)..1, f (x (t - s)))) p} 2 := by
  simpa only [isSepHamSol_id_iff] using
    isSepHamSol_of_isDDESSPS hf hf_cont ((isDDESSPS_id_iff f D x).mpr hx)

/-- Any solution `(x, y)` of the planar Hamiltonian ODE system (`g = id`) with minimal positive
period `2` under `Papers.arxiv_2207_13615.OddSignCond` and `ContinuousOn f D` has first
component `x` being a Special Symmetric Periodic Solution of the distributed DDE. -/
theorem isSSPS_of_isHamSol {f : ℝ → ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) (h : IsHamSol f D x y)
    (hT : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} 2) :
    IsSSPS f D x :=
  (isDDESSPS_id_iff f D x).mp
    (isDDESSPS_of_isSepHamSol hf hf_cont oddSignCond_id continuous_id
      ((isSepHamSol_id_iff f D x y).mpr h) hT)

/-- Existence of an SSPS for the distributed DDE (`g = id`) is equivalent to existence of a
`2`-periodic closed orbit of minimal positive period `2` for the planar Hamiltonian ODE system under
`Papers.arxiv_2207_13615.OddSignCond` and `ContinuousOn f D`. -/
theorem exists_isSSPS_iff_exists_isHamSol {f : ℝ → ℝ} {D : Set ℝ}
    (hf : OddSignCond f D) (hf_cont : ContinuousOn f D) :
    (∃ x : ℝ → ℝ, IsSSPS f D x) ↔
      ∃ x y : ℝ → ℝ, IsHamSol f D x y ∧
        IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p} 2 := by
  simpa only [isDDESSPS_id_iff, isSepHamSol_id_iff] using
    exists_isDDESSPS_iff_exists_isSepHamSol hf hf_cont oddSignCond_id continuous_id

/-! ### 4. Equivalence with the Delay-Averaged Equation (Appendix B) -/

/-- Any global solution `x` of the distributed DDE with `f` continuous on `D` gives a global
solution `v` of the delay-averaged equation (and hence also on `[0, ∞)`) satisfying
`v'(t) = -f (x t)` and `x t = ∫ s in 0..1, v (t - s)` everywhere. -/
theorem exists_isDelayAvgSol_of_isSol {f : ℝ → ℝ} {D : Set ℝ} {x : ℝ → ℝ}
    (hf : ContinuousOn f D) (hx : IsSol f D x) :
    ∃ v : ℝ → ℝ, IsDelayAvgSol f D v ∧ IsDelayAvgSolOn f D 0 v ∧
      (∀ t : ℝ, HasDerivAt v (-f (x t)) t) ∧ (∀ t : ℝ, x t = ∫ s in (0 : ℝ)..1, v (t - s)) := by
  have hg : Continuous (fun s ↦ f (x s)) := hf.comp_continuous hx.continuous hx.mem_domain
  let w : ℝ → ℝ := fun t ↦ -∫ u in (0 : ℝ)..t, f (x u)
  let c : ℝ := x 0 - ∫ s in (0 : ℝ)..1, w (-s)
  let v : ℝ → ℝ := fun t ↦ c + w t
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (-f (x t)) t := by
    intro t
    have hw : HasDerivAt w (-f (x t)) t :=
      (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).fun_neg
    simpa only [v] using hw.const_add c
  have hv_cont : Continuous v :=
    continuous_iff_continuousAt.mpr fun t ↦ (hv_deriv t).continuousAt
  have hv_int_neg : (∫ s in (0 : ℝ)..1, v (-s)) = x 0 := by
    have hw_cont : Continuous w :=
      continuous_iff_continuousAt.mpr fun t ↦
        ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
          (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).fun_neg).continuousAt
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 1 := intervalIntegrable_const
    have hint_w : IntervalIntegrable (fun s ↦ w (-s)) volume 0 1 :=
      (hw_cont.comp continuous_neg).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hint_c hint_w,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    dsimp only [c]
    ring
  let z : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, v (t - s)
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (-∫ s in (0 : ℝ)..1, f (x (t - s))) t := by
    intro t
    have hzd := hasDerivAt_unit_delay_of_continuous hv_cont t
    have hftc : (∫ u in (t - 1)..t, (-f (x u))) = v t - v (t - 1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hv_deriv u)
        (hg.neg.intervalIntegrable _ _)
    have heq : v t - v (t - 1) = -∫ s in (0 : ℝ)..1, f (x (t - s)) := by
      rw [← hftc, intervalIntegral.integral_neg, ← integral_unit_delay_eq]
    simpa only [z, heq] using hzd
  have hdiff_deriv : ∀ t : ℝ, HasDerivAt (fun u ↦ z u - x u) 0 t := fun t ↦ by
    simpa only [sub_self] using (hz_deriv t).fun_sub (hx.hasDerivAt t)
  have hz_eq : ∀ t : ℝ, x t = z t := by
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hdiff_deriv u).differentiableAt)
      (fun u ↦ (hdiff_deriv u).deriv) t 0
    have hz0 : z 0 = x 0 := by simpa only [z, zero_sub] using hv_int_neg
    linarith
  have hv_sol : IsDelayAvgSol f D v := fun t ↦ by
    have hzt : (∫ s in (0 : ℝ)..1, v (t - s)) = x t := (hz_eq t).symm
    refine ⟨hzt ▸ hx.mem_domain t, ?_⟩
    simpa only [hzt] using hv_deriv t
  exact ⟨v, hv_sol, hv_sol.on 0, hv_deriv, hz_eq⟩

/-- Any global solution `v` of the delay-averaged equation with `f` continuous on `D` yields a
global solution `t ↦ ∫ s in 0..1, v (t - s)` of the distributed DDE. -/
theorem isSol_of_isDelayAvgSol {f : ℝ → ℝ} {D : Set ℝ} {v : ℝ → ℝ}
    (hf : ContinuousOn f D) (hv : IsDelayAvgSol f D v) :
    IsSol f D (fun t ↦ ∫ s in (0 : ℝ)..1, v (t - s)) := by
  let x : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, v (t - s)
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (v t - v (t - 1)) t := fun t ↦
    hasDerivAt_unit_delay_of_continuous hv.continuous t
  have hx_cont : Continuous x :=
    continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hfx_cont : Continuous (fun u ↦ f (x u)) :=
    hf.comp_continuous hx_cont hv.mem_domain
  intro t
  refine ⟨hv.mem_domain t, ?_⟩
  have hftc : (∫ u in (t - 1)..t, (-f (x u))) = v t - v (t - 1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hv.hasDerivAt u)
      (hfx_cont.neg.intervalIntegrable _ _)
  have heq : v t - v (t - 1) = -∫ s in (0 : ℝ)..1, f (x (t - s)) := by
    rw [← hftc, intervalIntegral.integral_neg, ← integral_unit_delay_eq]
  simpa only [x, heq] using hx_deriv t

/-- Any solution `v` on `[0, ∞)` of the delay-averaged equation that is continuous on `[-1, ∞)`
yields a function `t ↦ ∫ s in 0..1, v (t - s)` satisfying the distributed DDE for all `t ≥ 1`. -/
theorem isSol_on_of_isDelayAvgSolOn {f : ℝ → ℝ} {D : Set ℝ} {v : ℝ → ℝ}
    (hf : ContinuousOn f D) (hv_cont : ContinuousOn v (Set.Ici (-1)))
    (hv : IsDelayAvgSolOn f D 0 v) :
    ∀ t : ℝ, 1 ≤ t →
      (∫ s in (0 : ℝ)..1, v (t - s)) ∈ D ∧
        HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..1, v (u - s))
          (-∫ s in (0 : ℝ)..1, f (∫ r in (0 : ℝ)..1, v (t - s - r))) t := by
  let x : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..1, v (u - s)
  intro t ht
  refine ⟨hv.mem_domain (by linarith : (0 : ℝ) ≤ t), ?_⟩
  have hx_deriv : HasDerivAt x (v t - v (t - 1)) t :=
    hasDerivAt_unit_delay_of_continuousOn (a := -1) (by linarith) hv_cont
  have hP_cont : ContinuousOn (fun y ↦ ∫ r in (-1 : ℝ)..y, v r) (Set.Icc (-1) t) := by
    have hsub : [[-1, t]] ⊆ Set.Ici (-1) :=
      ordConnected_Ici.uIcc_subset le_rfl (Set.mem_Ici.mpr (by linarith))
    have hint : IntervalIntegrable v volume (-1) t := (hv_cont.mono hsub).intervalIntegrable
    simpa only [uIcc_of_le (by linarith : (-1 : ℝ) ≤ t)] using
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hx_cont : ContinuousOn x (Set.Icc (t - 1) t) := by
    have hdiff_cont : ContinuousOn
        (fun u ↦ (∫ r in (-1 : ℝ)..u, v r) - ∫ r in (-1 : ℝ)..(u - 1), v r)
        (Set.Icc (t - 1) t) := by
      have hleft : ContinuousOn (fun u ↦ ∫ r in (-1 : ℝ)..u, v r) (Set.Icc (t - 1) t) :=
        hP_cont.mono fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
      have hright : ContinuousOn (fun u ↦ ∫ r in (-1 : ℝ)..(u - 1), v r) (Set.Icc (t - 1) t) :=
        hP_cont.comp (continuousOn_id.sub continuousOn_const)
          fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact hleft.sub hright
    refine hdiff_cont.congr fun u hu ↦ ?_
    have hsub1 : [[-1, u]] ⊆ Set.Ici (-1) :=
      ordConnected_Ici.uIcc_subset le_rfl (Set.mem_Ici.mpr (by linarith [hu.1]))
    have hsub2 : [[-1, u - 1]] ⊆ Set.Ici (-1) :=
      ordConnected_Ici.uIcc_subset le_rfl (Set.mem_Ici.mpr (by linarith [hu.1]))
    have hiu : IntervalIntegrable v volume (-1) u := (hv_cont.mono hsub1).intervalIntegrable
    have hiu1 : IntervalIntegrable v volume (-1) (u - 1) := (hv_cont.mono hsub2).intervalIntegrable
    dsimp only [x]
    rw [integral_unit_delay_eq, intervalIntegral.integral_interval_sub_left hiu hiu1]
  have hfx_cont : ContinuousOn (fun u ↦ -f (x u)) (Set.Icc (t - 1) t) :=
    (hf.comp hx_cont fun u hu ↦ hv.mem_domain (by linarith [hu.1])).neg
  have hfx_int : IntervalIntegrable (fun u ↦ -f (x u)) volume (t - 1) t := by
    rw [← uIcc_of_le (by linarith : t - 1 ≤ t)] at hfx_cont
    exact hfx_cont.intervalIntegrable
  have hftc : (∫ u in (t - 1)..t, (-f (x u))) = v t - v (t - 1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_) hfx_int
    rw [uIcc_of_le (by linarith : t - 1 ≤ t)] at hu
    exact hv.hasDerivAt (by linarith [hu.1])
  have heq : v t - v (t - 1) = -∫ s in (0 : ℝ)..1, f (x (t - s)) := by
    rw [← hftc, intervalIntegral.integral_neg, ← integral_unit_delay_eq]
  have hcongr_rhs : (∫ s in (0 : ℝ)..1, f (x (t - s))) =
      ∫ s in (0 : ℝ)..1, f (∫ r in (0 : ℝ)..1, v (t - s - r)) := rfl
  simpa only [x, heq, hcongr_rhs] using hx_deriv

end Papers.arxiv_2207_13615

end
