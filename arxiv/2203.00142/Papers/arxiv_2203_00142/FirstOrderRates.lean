module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Hansol Park, "Mean field
   Kuramoto models on graphs", arXiv:2203.00142v1, https://arxiv.org/abs/2203.00142. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00142.FirstOrderComplete
public import Papers.arxiv_2203_00142.Defs

import Papers.arxiv_2203_00142.FirstOrderGraph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Complete-Graph Kuramoto Convergence Rates

Formalization of Lemma , the differential-inequality rate bounds
`\eqref{F-8}`–`\eqref{F-10-1}`, and the concrete Section 5.1 convergence-rate examples on
`Fin 4` from `arXiv:2203.00142v1` (*Mean field Kuramoto models on graphs* by Wuchen Li and
Hansol Park) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00142.kuramoto_rate_explicit`: explicit solution to
  `x'(t) = C (1 - x(t))^α` for `α ≥ 1` (Lemma ).
* `Papers.arxiv_2203_00142.kuramoto_rate_finite_time_hitting`: finite-time hitting bound and
  explicit truncated power solution for `0 < α < 1` (`\eqref{F-10-1}`).
* `Papers.arxiv_2203_00142.completeFirstOrder_minPow_deriv_bounds`: differential inequalities
  `\eqref{F-8}`–`\eqref{F-9}` for `θ(x, y) = min(x, y)^α` (`α ≥ 1`).
* `Papers.arxiv_2203_00142.completeFirstOrder_minPow_rates`: two-sided convergence-rate bounds
  `\eqref{F-10}`–`\eqref{F-10-1}` and asymptotic convergence `ρ t → Pi.single j₀ 1`.
* `Papers.arxiv_2203_00142.completeFirstOrder_section5_1_rates`: Section 5.1 concrete rate
  bounds on `Fin 4` for `α = 1, 2, 3`.
* `Papers.arxiv_2203_00142.exists_solvesCompleteFirstOrder_minPowWeight`,
  `Papers.arxiv_2203_00142.completeFirstOrder_section5_1_nonvacuity`: global existence on the
  probability simplex for `minPowWeight α` (`α ≥ 1`) and Section 5.1 non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2203_00142

open Set Filter Topology
open scoped BigOperators

section ConvergenceRates

/-- Lemma  (L580–592): explicit solution to `x'(t) = C (1 - x(t))^α` (`C > 0`,
`α ≥ 1`, `x 0 < 1`) for all `t ≥ 0`. -/
theorem kuramoto_rate_explicit {x : ℝ → ℝ} {C α : ℝ} (hC : 0 < C) (hα : 1 ≤ α) (hx0 : x 0 < 1)
    (hderiv : ∀ t ≥ 0, HasDerivAt x (C * (1 - x t) ^ α) t) :
    (∀ t ≥ 0, x t < 1) ∧
      (α = 1 → ∀ t ≥ 0, x t = 1 - (1 - x 0) * Real.exp (-C * t)) ∧
      (1 < α → ∀ t ≥ 0,
        x t = 1 - ((1 - x 0) ^ (1 - α) + C * (α - 1) * t) ^ (-(α - 1)⁻¹)) := by
  rcases hα.eq_or_lt with rfl | hα_gt
  · have hformula : ∀ t ≥ 0, x t = 1 - (1 - x 0) * Real.exp (-C * t) := fun t ht ↦ by
      let g : ℝ → ℝ := fun s ↦ Real.exp (C * s) * (1 - x s)
      have hg_deriv : ∀ s ∈ Icc 0 t, HasDerivAt g 0 s := fun s hs ↦ by
        have hexp : HasDerivAt (fun u ↦ Real.exp (C * u)) (C * Real.exp (C * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul C).exp
        refine (hexp.mul ((hderiv s hs.1).const_sub 1)).congr_deriv ?_
        rw [Real.rpow_one]; ring
      have hconst : g t = g 0 := (ht.eq_or_lt).elim (fun h ↦ h ▸ rfl) fun hpos ↦ by
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hpos
          (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ hg_deriv s (Ioo_subset_Icc_self hs))
        have hc' := hc.symm; rw [sub_zero, div_eq_zero_iff] at hc'
        exact sub_eq_zero.mp (hc'.resolve_right hpos.ne')
      have h1x : 1 - x t = (1 - x 0) * Real.exp (-C * t) := by
        calc 1 - x t = Real.exp (-C * t) * g t := by
              dsimp [g]; rw [← mul_assoc, ← Real.exp_add]; simp
          _ = (1 - x 0) * Real.exp (-C * t) := by rw [hconst]; simp [g, mul_comm]
      linarith
    exact ⟨fun t ht ↦ by
        rw [hformula t ht]; linarith [mul_pos (sub_pos.mpr hx0) (Real.exp_pos (-C * t))],
      fun _ ↦ hformula, fun hlt ↦ absurd rfl hlt.ne⟩
  · have hexp_inv : (1 - α) * -(α - 1)⁻¹ = 1 := by
      have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα_gt.ne'; field_simp [hne]; ring
    have hlt_all : ∀ t ≥ 0, x t < 1 := fun T hT ↦ by
      by_contra hnot
      let S : Set ℝ := {t ∈ Icc 0 T | 1 ≤ x t}
      have hx_cont : ContinuousOn x (Icc 0 T) :=
        fun s hs ↦ (hderiv s hs.1).continuousAt.continuousWithinAt
      let t₀ : ℝ := sInf S
      have ht₀_mem : t₀ ∈ S :=
        (hx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
          ⟨T, ⟨hT, le_rfl⟩, not_lt.mp hnot⟩ ⟨0, fun _ ht ↦ ht.1.1⟩
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by linarith [h0 ▸ ht₀_mem.2]
      have hx_before : ∀ s ∈ Ico 0 t₀, x s < 1 := fun s hs ↦ by
        by_contra hge
        exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩
          ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, not_lt.mp hge⟩)
      let g : ℝ → ℝ := fun s ↦ (1 - x s) ^ (1 - α)
      have hg_deriv : ∀ s ∈ Ico 0 t₀, HasDerivAt g (C * (α - 1)) s := fun s hs ↦ by
        have hpos : 0 < 1 - x s := sub_pos.mpr (hx_before s hs)
        refine (((hderiv s hs.1).const_sub 1).rpow_const (p := 1 - α)
          (Or.inl hpos.ne')).congr_deriv ?_
        have hmul : (1 - x s) ^ (1 - α - 1) * (1 - x s) ^ α = 1 := by
          rw [← Real.rpow_add hpos]; simp
        linear_combination (C * (α - 1)) * hmul
      have hg_eq : ∀ s ∈ Ico 0 t₀, g s = (1 - x 0) ^ (1 - α) + C * (α - 1) * s := fun s hs ↦
        (hs.1.eq_or_lt).elim (fun h0 ↦ by simp [g, ← h0]) fun hpos ↦ by
          obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ C * (α - 1)) hpos
            (fun u hu ↦ (hg_deriv u ⟨hu.1, hu.2.trans_lt hs.2⟩).continuousAt.continuousWithinAt)
            (fun u hu ↦ hg_deriv u ⟨hu.1.le, hu.2.le.trans_lt hs.2⟩)
          have hdiv := hc.symm; rw [sub_zero, div_eq_iff hpos.ne'] at hdiv
          dsimp [g] at hdiv ⊢; linarith
      have hbase_pos : 0 < (1 - x 0) ^ (1 - α) + C * (α - 1) * t₀ :=
        add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hx0) _) (by positivity)
      have hlim_rhs : Tendsto (fun s ↦ ((1 - x 0) ^ (1 - α) + C * (α - 1) * s) ^ (-(α - 1)⁻¹))
          (𝓝[<] t₀) (𝓝 (((1 - x 0) ^ (1 - α) + C * (α - 1) * t₀) ^ (-(α - 1)⁻¹))) :=
        (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow continuousAt_const
          (Or.inl hbase_pos.ne')).tendsto).mono_left nhdsWithin_le_nhds
      have hlim_lhs : Tendsto (fun s ↦ 1 - x s) (𝓝[<] t₀) (𝓝 (1 - x t₀)) :=
        ((continuousAt_const.sub (hderiv t₀ ht₀_mem.1.1).continuousAt).tendsto).mono_left
          nhdsWithin_le_nhds
      have hev_Ioo : ∀ᶠ s in 𝓝[<] t₀,
          1 - x s = ((1 - x 0) ^ (1 - α) + C * (α - 1) * s) ^ (-(α - 1)⁻¹) :=
        Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₀_pos) fun s hs ↦ by
          have hpos : 0 < 1 - x s := sub_pos.mpr (hx_before s ⟨hs.1.le, hs.2⟩)
          rw [← hg_eq s ⟨hs.1.le, hs.2⟩]
          dsimp [g]; rw [← Real.rpow_mul hpos.le, hexp_inv, Real.rpow_one]
      have heq_t₀ : 1 - x t₀ = ((1 - x 0) ^ (1 - α) + C * (α - 1) * t₀) ^ (-(α - 1)⁻¹) :=
        tendsto_nhds_unique (hlim_lhs.congr' hev_Ioo) hlim_rhs
      have hpos_t₀ : 0 < ((1 - x 0) ^ (1 - α) + C * (α - 1) * t₀) ^ (-(α - 1)⁻¹) :=
        Real.rpow_pos_of_pos hbase_pos _
      linarith [ht₀_mem.2]
    refine ⟨hlt_all, fun heq ↦ absurd heq hα_gt.ne', fun _ t ht ↦ ?_⟩
    let g : ℝ → ℝ := fun s ↦ (1 - x s) ^ (1 - α)
    have hg_deriv : ∀ s ≥ 0, HasDerivAt g (C * (α - 1)) s := fun s hs ↦ by
      have hpos : 0 < 1 - x s := sub_pos.mpr (hlt_all s hs)
      refine (((hderiv s hs).const_sub 1).rpow_const (p := 1 - α) (Or.inl hpos.ne')).congr_deriv ?_
      have hmul : (1 - x s) ^ (1 - α - 1) * (1 - x s) ^ α = 1 := by rw [← Real.rpow_add hpos]; simp
      linear_combination (C * (α - 1)) * hmul
    have hg_eq : g t = (1 - x 0) ^ (1 - α) + C * (α - 1) * t := (ht.eq_or_lt).elim
      (fun h0 ↦ by simp [g, ← h0]) fun hpos ↦ by
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ C * (α - 1)) hpos
          (fun s hs ↦ (hg_deriv s hs.1).continuousAt.continuousWithinAt)
          (fun s hs ↦ hg_deriv s hs.1.le)
        have hdiv := hc.symm; rw [sub_zero, div_eq_iff hpos.ne'] at hdiv
        dsimp [g] at hdiv ⊢; linarith
    have h1x : 1 - x t = ((1 - x 0) ^ (1 - α) + C * (α - 1) * t) ^ (-(α - 1)⁻¹) := by
      rw [← hg_eq]; dsimp [g]; rw [← Real.rpow_mul (sub_pos.mpr (hlt_all t ht)).le, hexp_inv,
        Real.rpow_one]
    linarith

/-- Finite-time hitting for `α < 1` (covering `0 < α < 1`, `\eqref{F-10-1}`, L605): any solution
remaining `< 1` on `[0, T]` satisfies `T < (1 - x₀)^(1 - α) / (C * (1 - α))`, and the explicit
truncated power solution reaches `1` at `T_*`. -/
theorem kuramoto_rate_finite_time_hitting {C α : ℝ} (hC : 0 < C) (hα1 : α < 1)
    {x₀ : ℝ} (hx₀ : x₀ < 1) :
    (∀ {x : ℝ → ℝ} {T : ℝ}, 0 ≤ T → (∀ t ∈ Icc 0 T, HasDerivAt x (C * (1 - x t) ^ α) t) →
      x 0 = x₀ → (∀ t ∈ Icc 0 T, x t < 1) → T < (1 - x₀) ^ (1 - α) / (C * (1 - α))) ∧
      (let T_star : ℝ := (1 - x₀) ^ (1 - α) / (C * (1 - α))
       let x_sol : ℝ → ℝ :=
         fun t ↦ 1 - (max 0 ((1 - x₀) ^ (1 - α) - C * (1 - α) * t)) ^ (1 - α)⁻¹
       x_sol 0 = x₀ ∧ x_sol T_star = 1 ∧
         ∀ t ∈ Ico 0 T_star, HasDerivAt x_sol (C * (1 - x_sol t) ^ α) t) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨fun {x T} hT hderiv hx0 hlt ↦ ?_, ?_⟩
  · let g : ℝ → ℝ := fun s ↦ (1 - x s) ^ (1 - α)
    have hg_deriv : ∀ s ∈ Icc 0 T, HasDerivAt g (-C * (1 - α)) s := fun s hs ↦ by
      have hpos : 0 < 1 - x s := sub_pos.mpr (hlt s hs)
      refine (((hderiv s hs).const_sub 1).rpow_const (p := 1 - α) (Or.inl hpos.ne')).congr_deriv ?_
      have hmul : (1 - x s) ^ (1 - α - 1) * (1 - x s) ^ α = 1 := by rw [← Real.rpow_add hpos]; simp
      calc -(C * (1 - x s) ^ α) * (1 - α) * (1 - x s) ^ (1 - α - 1)
          = -C * (1 - α) * ((1 - x s) ^ (1 - α - 1) * (1 - x s) ^ α) := by ring
        _ = -C * (1 - α) := by rw [hmul, mul_one]
    have hgT : g T = (1 - x₀) ^ (1 - α) - C * (1 - α) * T := (hT.eq_or_lt).elim
      (fun h0 ↦ by simp [g, ← h0, hx0]) fun hpos ↦ by
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ -C * (1 - α)) hpos
          (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ hg_deriv s (Ioo_subset_Icc_self hs))
        have hdiv := hc.symm; rw [sub_zero, div_eq_iff hpos.ne'] at hdiv
        dsimp [g] at hdiv ⊢; rw [hx0] at hdiv; linarith
    have hgT_pos : 0 < g T := Real.rpow_pos_of_pos (sub_pos.mpr (hlt T ⟨hT, le_rfl⟩)) _
    rw [hgT] at hgT_pos; rw [lt_div_iff₀ (mul_pos hC h1α)]; linarith
  · intro T_star x_sol
    have hx₀_pos : 0 < 1 - x₀ := sub_pos.mpr hx₀
    have hTstar_eq : C * (1 - α) * T_star = (1 - x₀) ^ (1 - α) := by
      dsimp [T_star]; field_simp [hC.ne', h1α.ne']
    refine ⟨?_, ?_, fun t ht ↦ ?_⟩
    · dsimp [x_sol]; rw [mul_zero, sub_zero, max_eq_right (Real.rpow_pos_of_pos hx₀_pos _).le,
        ← Real.rpow_mul hx₀_pos.le, mul_inv_cancel₀ h1α.ne', Real.rpow_one]; ring
    · dsimp [x_sol]
      rw [hTstar_eq, sub_self, max_self, Real.zero_rpow (inv_ne_zero h1α.ne'), sub_zero]
    · have hbase_pos : 0 < (1 - x₀) ^ (1 - α) - C * (1 - α) * t := by
        linarith [mul_lt_mul_of_pos_left ht.2 (mul_pos hC h1α)]
      have hlin : HasDerivAt (fun u ↦ (1 - x₀) ^ (1 - α) - C * (1 - α) * u)
          (-C * (1 - α)) t := by
        simpa using ((hasDerivAt_id t).const_mul (C * (1 - α))).const_sub ((1 - x₀) ^ (1 - α))
      have hev : (fun u ↦ 1 - ((1 - x₀) ^ (1 - α) - C * (1 - α) * u) ^ (1 - α)⁻¹) =ᶠ[𝓝 t]
          x_sol := Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun u hu ↦ by
        have hupos : 0 ≤ (1 - x₀) ^ (1 - α) - C * (1 - α) * u := by
          linarith [mul_lt_mul_of_pos_left (mem_Iio.mp hu) (mul_pos hC h1α)]
        simp [x_sol, max_eq_right hupos]
      refine ((hlin.rpow_const (p := (1 - α)⁻¹) (Or.inl hbase_pos.ne')).const_sub 1
        |>.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      have hx_diff : 1 - x_sol t = ((1 - x₀) ^ (1 - α) - C * (1 - α) * t) ^ (1 - α)⁻¹ := by
        simp [x_sol, max_eq_right hbase_pos.le]
      rw [hx_diff, ← Real.rpow_mul hbase_pos.le,
        show (1 - α)⁻¹ - 1 = (1 - α)⁻¹ * α by field_simp [h1α.ne']; ring]
      have hinv : (1 - α) * (1 - α)⁻¹ = 1 := mul_inv_cancel₀ h1α.ne'
      linear_combination C * ((1 - x₀) ^ (1 - α) - C * (1 - α) * t) ^ ((1 - α)⁻¹ * α) * hinv

/-- Differential inequalities `\eqref{F-8}` and `\eqref{F-9}` (L548–578) for
`θ = minPowWeight α` (`α ≥ 1`) when `ρ 0 j₀` is the strict maximum and `ρ 0 j₀ < 1`. -/
theorem completeFirstOrder_minPow_deriv_bounds {V : Type*} [Fintype V] [DecidableEq V] {κ α : ℝ}
    (hκ : 0 < κ) (hα : 1 ≤ α) {ρ : ℝ → V → ℝ}
    (hsol : SolvesCompleteFirstOrder κ (minPowWeight α) ρ)
    {j₀ : V} (hne : (Finset.univ.erase j₀).Nonempty)
    (hinit : ∀ j ≠ j₀, ρ 0 j < ρ 0 j₀) (hx0 : ρ 0 j₀ < 1) :
    let g₀ : ℝ := ρ 0 j₀ - (Finset.univ.erase j₀).sup' hne (fun k ↦ ρ 0 k)
    let C₁ : ℝ := κ * g₀ * ((Fintype.card V - 1 : ℕ) : ℝ) ^ (1 - α)
    let C₂ : ℝ := κ * ((Fintype.card V - 1 : ℕ) : ℝ)
    0 < g₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      (∀ t ≥ 0, (∀ j ≠ j₀, ρ t j < ρ t j₀) ∧ ρ t j₀ < 1 ∧
        C₁ * (1 - ρ t j₀) ^ α ≤
          κ * ∑ k : V, minPowWeight α (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t k) ∧
        κ * ∑ k : V, minPowWeight α (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t k) ≤
          C₂ * (1 - ρ t j₀) ^ α) := by
  intro g₀ C₁ C₂
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hgap := completeFirstOrder_gap_ge_of_minProfile hκ (fun u ↦ (max u 0) ^ α)
    (fun x hx y hy ↦ by
      rw [minPowWeight_of_nonneg α hx.1 hy.1]; exact Real.rpow_nonneg (le_min hx.1 hy.1) _)
    (fun x hx y hy ↦ by
      rw [minPowWeight_of_nonneg α hx.1 hy.1, max_eq_left (le_min hx.1 hy.1)]) hsol hne hinit
  have hg₀_pos : 0 < g₀ := by
    obtain ⟨k₀, hk₀, hsup⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ ρ 0 k)
    dsimp [g₀]; rw [hsup]; exact sub_pos.mpr (hinit k₀ (Finset.mem_erase.mp hk₀).1)
  have hcard_erase : (Finset.univ.erase j₀).card = Fintype.card V - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ j₀)
  have hcard_pos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := by
    rw [← hcard_erase]; exact Nat.cast_pos.mpr hne.card_pos
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hlt_j : ∀ t ≥ 0, ∀ j ≠ j₀, ρ t j < ρ t j₀ := fun t ht j hj ↦ by
    have hg := hgap t ht j hj; change g₀ ≤ ρ t j₀ - ρ t j at hg; linarith
  have hsum_rem : ∀ t ≥ 0, ∑ k ∈ Finset.univ.erase j₀, ρ t k = 1 - ρ t j₀ := fun t ht ↦ by
    have h1 := (hsol.prob t ht).sum_eq_one
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at h1; linarith
  have hderiv_le : ∀ t ≥ 0,
      κ * ∑ k : V, minPowWeight α (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t k) ≤
        C₂ * (1 - ρ t j₀) ^ α := by
    intro t ht; have hprob := hsol.prob t ht
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), sub_self, mul_zero, zero_add]
    calc κ * ∑ k ∈ Finset.univ.erase j₀, minPowWeight α (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t k)
        ≤ κ * ∑ _k ∈ Finset.univ.erase j₀, (1 - ρ t j₀) ^ α := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) hκ.le
          have hk_lt := (hlt_j t ht k (Finset.mem_erase.mp hk).1).le
          have hk_rem : ρ t k ≤ 1 - ρ t j₀ :=
            hsum_rem t ht ▸ Finset.single_le_sum (fun m _ ↦ hprob.nonneg m) hk
          rw [minPowWeight_of_nonneg α (hprob.nonneg j₀) (hprob.nonneg k), min_eq_right hk_lt]
          have hdiff_le : ρ t j₀ - ρ t k ≤ 1 := by
            linarith [(hprob.mem_Icc j₀).2, (hprob.mem_Icc k).1]
          calc ρ t k ^ α * (ρ t j₀ - ρ t k) ≤ (1 - ρ t j₀) ^ α * 1 :=
                mul_le_mul (Real.rpow_le_rpow (hprob.nonneg k) hk_rem hα_pos.le)
                  hdiff_le (sub_nonneg.mpr hk_lt)
                  (Real.rpow_nonneg (sub_nonneg.mpr (hprob.le_one j₀)) α)
            _ = _ := mul_one _
      _ = C₂ * (1 - ρ t j₀) ^ α := by simp [C₂, Finset.sum_const, hcard_erase, nsmul_eq_mul]; ring
  have hderiv_ge : ∀ t ≥ 0,
      C₁ * (1 - ρ t j₀) ^ α ≤
        κ * ∑ k : V, minPowWeight α (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t k) := by
    intro t ht; have hprob := hsol.prob t ht
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), sub_self, mul_zero, zero_add]
    have hterm_ge : g₀ * ∑ k ∈ Finset.univ.erase j₀, ρ t k ^ α ≤
        ∑ k ∈ Finset.univ.erase j₀, minPowWeight α (ρ t j₀) (ρ t k) * (ρ t j₀ - ρ t k) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_ne := (Finset.mem_erase.mp hk).1
      rw [minPowWeight_of_nonneg α (hprob.nonneg j₀) (hprob.nonneg k),
        min_eq_right (hlt_j t ht k hk_ne).le, mul_comm g₀]
      exact mul_le_mul_of_nonneg_left (hgap t ht k hk_ne) (Real.rpow_nonneg (hprob.nonneg k) α)
    have hholder := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ.erase j₀)
      (f := fun k ↦ ρ t k) hα (fun k _ ↦ hprob.nonneg k)
    rw [hsum_rem t ht, hcard_erase] at hholder
    have hrpow_sum : ((Fintype.card V - 1 : ℕ) : ℝ) ^ (1 - α) * (1 - ρ t j₀) ^ α ≤
        ∑ k ∈ Finset.univ.erase j₀, ρ t k ^ α := by
      have hexp : ((Fintype.card V - 1 : ℕ) : ℝ) ^ (1 - α) *
          ((Fintype.card V - 1 : ℕ) : ℝ) ^ (α - 1) = 1 := by
        rw [← Real.rpow_add hcard_pos]; simp
      calc _ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) ^ (1 - α) *
              (((Fintype.card V - 1 : ℕ) : ℝ) ^ (α - 1) *
                ∑ k ∈ Finset.univ.erase j₀, ρ t k ^ α) :=
            mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hcard_pos.le (1 - α))
        _ = _ := by rw [← mul_assoc, hexp, one_mul]
    calc C₁ * (1 - ρ t j₀) ^ α =
          κ * (g₀ * (((Fintype.card V - 1 : ℕ) : ℝ) ^ (1 - α) * (1 - ρ t j₀) ^ α)) := by
          dsimp [C₁]; ring
      _ ≤ κ * (g₀ * ∑ k ∈ Finset.univ.erase j₀, ρ t k ^ α) := by gcongr
      _ ≤ _ := by gcongr
  have hlt_one : ∀ t ≥ 0, ρ t j₀ < 1 := fun t ht ↦ by
    let h : ℝ → ℝ := fun s ↦ Real.exp (C₂ * s) * (1 - ρ s j₀)
    have hh_deriv : ∀ s ≥ 0, HasDerivAt h (Real.exp (C₂ * s) * (C₂ * (1 - ρ s j₀) -
        κ * ∑ k : V, minPowWeight α (ρ s j₀) (ρ s k) * (ρ s j₀ - ρ s k))) s := fun s hs ↦ by
      have hexp : HasDerivAt (fun u ↦ Real.exp (C₂ * u)) (C₂ * Real.exp (C₂ * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul C₂).exp
      exact (hexp.mul ((hsol.deriv s hs j₀).const_sub 1)).congr_deriv (by ring)
    have hh_mono : MonotoneOn h (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hh_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hhs := interior_subset hs; have hprob := hsol.prob s hhs
        have h1m := Real.rpow_le_self_of_le_one (sub_nonneg.mpr (hprob.le_one j₀))
          (by linarith [hprob.nonneg j₀]) hα
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
          ((hderiv_le s hhs).trans (mul_le_mul_of_nonneg_left h1m hC₂_pos.le))))
    have ht_pos : 0 < Real.exp (C₂ * t) * (1 - ρ t j₀) := (by simp [h, sub_pos.mpr hx0] :
      0 < h 0).trans_le (hh_mono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht)
    by_contra hle; have hle' : 1 - ρ t j₀ ≤ 0 := by linarith [not_lt.mp hle]
    linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (C₂ * t)).le hle']
  exact ⟨hg₀_pos, hC₁_pos, hC₂_pos, fun t ht ↦
    ⟨hlt_j t ht, hlt_one t ht, hderiv_ge t ht, hderiv_le t ht⟩⟩

/-- Two-sided convergence-rate estimates (`\eqref{F-10}`–`\eqref{F-10-1}`) for
`θ = minPowWeight α` (`α ≥ 1`) when `ρ 0 j₀` is the strict maximum and `ρ 0 j₀ < 1`, plus
asymptotic convergence `ρ t → Pi.single j₀ 1`. -/
theorem completeFirstOrder_minPow_rates {V : Type*} [Fintype V] [DecidableEq V] {κ α : ℝ}
    (hκ : 0 < κ) (hα : 1 ≤ α) {ρ : ℝ → V → ℝ}
    (hsol : SolvesCompleteFirstOrder κ (minPowWeight α) ρ)
    {j₀ : V} (hne : (Finset.univ.erase j₀).Nonempty)
    (hinit : ∀ j ≠ j₀, ρ 0 j < ρ 0 j₀) (hx0 : ρ 0 j₀ < 1) :
    let g₀ : ℝ := ρ 0 j₀ - (Finset.univ.erase j₀).sup' hne (fun k ↦ ρ 0 k)
    let C₁ : ℝ := κ * g₀ * ((Fintype.card V - 1 : ℕ) : ℝ) ^ (1 - α)
    let C₂ : ℝ := κ * ((Fintype.card V - 1 : ℕ) : ℝ)
    (α = 1 → ∀ t ≥ 0,
      (1 - ρ 0 j₀) * Real.exp (-C₂ * t) ≤ 1 - ρ t j₀ ∧
        1 - ρ t j₀ ≤ (1 - ρ 0 j₀) * Real.exp (-C₁ * t)) ∧
      (1 < α → ∀ t ≥ 0,
        ((1 - ρ 0 j₀) ^ (1 - α) + C₂ * (α - 1) * t) ^ (-(α - 1)⁻¹) ≤ 1 - ρ t j₀ ∧
          1 - ρ t j₀ ≤ ((1 - ρ 0 j₀) ^ (1 - α) + C₁ * (α - 1) * t) ^ (-(α - 1)⁻¹)) ∧
      Tendsto ρ atTop (𝓝 (Pi.single j₀ (1 : ℝ))) := by
  intro g₀ C₁ C₂
  obtain ⟨_, hC₁_pos, hC₂_pos, hbd⟩ :=
    completeFirstOrder_minPow_deriv_bounds hκ hα hsol hne hinit hx0
  have hrate1 : α = 1 → ∀ t ≥ 0,
      (1 - ρ 0 j₀) * Real.exp (-C₂ * t) ≤ 1 - ρ t j₀ ∧
        1 - ρ t j₀ ≤ (1 - ρ 0 j₀) * Real.exp (-C₁ * t) := fun hα1 t ht ↦ by
    subst hα1
    have hexp_deriv : ∀ C : ℝ, ∀ s ≥ 0, HasDerivAt (fun u ↦ Real.exp (C * u) * (1 - ρ u j₀))
        (Real.exp (C * s) * (C * (1 - ρ s j₀) -
          κ * ∑ k : V, minPowWeight 1 (ρ s j₀) (ρ s k) * (ρ s j₀ - ρ s k))) s := fun C s hs ↦
      ((by simpa [mul_comm] using ((hasDerivAt_id s).const_mul C).exp :
        HasDerivAt (fun u ↦ Real.exp (C * u)) (C * Real.exp (C * s)) s).mul
          ((hsol.deriv s hs j₀).const_sub 1)).congr_deriv (by ring)
    have hlow := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs ↦ (hexp_deriv C₂ s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hexp_deriv C₂ s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (by
        have h := (hbd s (interior_subset hs)).2.2.2; rwa [Real.rpow_one] at h))))
      (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    have hup := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hexp_deriv C₁ s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hexp_deriv C₁ s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (by
        have h := (hbd s (interior_subset hs)).2.2.1; rwa [Real.rpow_one] at h))))
      (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    simp only [mul_zero, Real.exp_zero, one_mul] at hlow hup
    refine ⟨?_, ?_⟩
    · calc (1 - ρ 0 j₀) * Real.exp (-C₂ * t) ≤
            (Real.exp (C₂ * t) * (1 - ρ t j₀)) * Real.exp (-C₂ * t) :=
            mul_le_mul_of_nonneg_right hlow (Real.exp_pos _).le
        _ = 1 - ρ t j₀ := by rw [mul_comm _ (1 - ρ t j₀), mul_assoc, ← Real.exp_add]; simp
    · calc 1 - ρ t j₀ = Real.exp (-C₁ * t) * (Real.exp (C₁ * t) * (1 - ρ t j₀)) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ (1 - ρ 0 j₀) * Real.exp (-C₁ * t) := by
            rw [mul_comm (1 - ρ 0 j₀) _]
            exact mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
  have hrate_gt : 1 < α → ∀ t ≥ 0,
      ((1 - ρ 0 j₀) ^ (1 - α) + C₂ * (α - 1) * t) ^ (-(α - 1)⁻¹) ≤ 1 - ρ t j₀ ∧
        1 - ρ t j₀ ≤ ((1 - ρ 0 j₀) ^ (1 - α) + C₁ * (α - 1) * t) ^ (-(α - 1)⁻¹) := by
    intro hα_gt t ht
    let u : ℝ → ℝ := fun s ↦ (1 - ρ s j₀) ^ (1 - α)
    have hu_deriv : ∀ s ≥ 0, HasDerivAt u ((α - 1) * (1 - ρ s j₀) ^ (-α) *
        (κ * ∑ k : V, minPowWeight α (ρ s j₀) (ρ s k) * (ρ s j₀ - ρ s k))) s := fun s hs ↦
      (((hsol.deriv s hs j₀).const_sub 1).rpow_const (p := 1 - α)
        (Or.inl (sub_pos.mpr (hbd s hs).2.1).ne')).congr_deriv
        (by rw [show 1 - α - 1 = -α by ring]; ring)
    have hu_bounds : u 0 + C₁ * (α - 1) * t ≤ u t ∧ u t ≤ u 0 + C₂ * (α - 1) * t :=
      (ht.eq_or_lt).elim (fun h0 ↦ by simp [← h0]) fun ht_pos ↦ by
        obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope u _ ht_pos
          (fun s hs ↦ (hu_deriv s hs.1).continuousAt.continuousWithinAt)
          (fun s hs ↦ hu_deriv s hs.1.le)
        have hc0 := hc.1.le; have hpos_c := sub_pos.mpr (hbd c hc0).2.1
        have hmul_c : (1 - ρ c j₀) ^ (-α) * (1 - ρ c j₀) ^ α = 1 := by
          rw [← Real.rpow_add hpos_c]; simp
        have h1 := (hbd c hc0).2.2.1; have h2 := (hbd c hc0).2.2.2
        have hnn : 0 ≤ (α - 1) * (1 - ρ c j₀) ^ (-α) :=
          mul_nonneg (sub_nonneg.mpr hα) (Real.rpow_nonneg hpos_c.le _)
        have hc_ge : C₁ * (α - 1) ≤ (u t - u 0) / t := by
          rw [show (u t - u 0) / t = (u t - u 0) / (t - 0) by rw [sub_zero], ← hc_eq]
          calc C₁ * (α - 1) = (α - 1) * (1 - ρ c j₀) ^ (-α) * (C₁ * (1 - ρ c j₀) ^ α) := by
                rw [show (α - 1) * (1 - ρ c j₀) ^ (-α) * (C₁ * (1 - ρ c j₀) ^ α) =
                  C₁ * (α - 1) * ((1 - ρ c j₀) ^ (-α) * (1 - ρ c j₀) ^ α) by ring, hmul_c, mul_one]
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 hnn
        have hc_le : (u t - u 0) / t ≤ C₂ * (α - 1) := by
          rw [show (u t - u 0) / t = (u t - u 0) / (t - 0) by rw [sub_zero], ← hc_eq]
          calc _ ≤ (α - 1) * (1 - ρ c j₀) ^ (-α) * (C₂ * (1 - ρ c j₀) ^ α) :=
                mul_le_mul_of_nonneg_left h2 hnn
            _ = C₂ * (α - 1) := by
                rw [show (α - 1) * (1 - ρ c j₀) ^ (-α) * (C₂ * (1 - ρ c j₀) ^ α) =
                  C₂ * (α - 1) * ((1 - ρ c j₀) ^ (-α) * (1 - ρ c j₀) ^ α) by ring, hmul_c, mul_one]
        rw [le_div_iff₀ ht_pos] at hc_ge; rw [div_le_iff₀ ht_pos] at hc_le
        exact ⟨by linarith, by linarith⟩
    have hexp_neg : -(α - 1)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (sub_pos.mpr hα_gt))
    have hexp_inv : (1 - α) * -(α - 1)⁻¹ = 1 := by
      have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα_gt.ne'; field_simp [hne]; ring
    have h1x : 1 - ρ t j₀ = (u t) ^ (-(α - 1)⁻¹) := by
      dsimp [u]; rw [← Real.rpow_mul (sub_pos.mpr (hbd t ht).2.1).le, hexp_inv, Real.rpow_one]
    have hbase1 : 0 < u 0 + C₁ * (α - 1) * t := by
      have h1 : 0 < (1 - ρ 0 j₀) ^ (1 - α) := Real.rpow_pos_of_pos (sub_pos.mpr hx0) _
      have h2 : 0 ≤ C₁ * (α - 1) * t := mul_nonneg (mul_nonneg hC₁_pos.le (sub_nonneg.mpr hα)) ht
      dsimp [u]; linarith
    rw [h1x]
    exact ⟨Real.rpow_le_rpow_of_nonpos (hbase1.trans_le hu_bounds.1) hu_bounds.2 hexp_neg.le,
      Real.rpow_le_rpow_of_nonpos hbase1 hu_bounds.1 hexp_neg.le⟩
  have hlim : Tendsto ρ atTop (𝓝 (Pi.single j₀ (1 : ℝ))) := by
    have hlim_j₀ : Tendsto (fun t ↦ ρ t j₀) atTop (𝓝 1) := by
      have hdiff_zero : Tendsto (fun t ↦ 1 - ρ t j₀) atTop (𝓝 0) := by
        rcases hα.eq_or_lt with hα1 | hα_gt
        · have hexp_lim :
              Tendsto (fun t ↦ (1 - ρ 0 j₀) * Real.exp (-C₁ * t)) atTop (𝓝 0) := by
            simpa using Filter.Tendsto.const_mul (1 - ρ 0 j₀) (Real.tendsto_exp_atBot.comp
              (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hC₁_pos)))
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
            ((eventually_ge_atTop 0).mono fun t ht ↦ sub_nonneg.mpr (hbd t ht).2.1.le)
            ((eventually_ge_atTop 0).mono fun t ht ↦ (hrate1 hα1.symm t ht).2)
        · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            ((tendsto_rpow_neg_atTop (inv_pos.mpr (sub_pos.mpr hα_gt))).comp
              (Filter.tendsto_atTop_add_const_left atTop ((1 - ρ 0 j₀) ^ (1 - α))
                (tendsto_id.const_mul_atTop (mul_pos hC₁_pos (sub_pos.mpr hα_gt)))))
            ((eventually_ge_atTop 0).mono fun t ht ↦ sub_nonneg.mpr (hbd t ht).2.1.le)
            ((eventually_ge_atTop 0).mono fun t ht ↦ (hrate_gt hα_gt t ht).2)
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hdiff_zero
    rw [tendsto_pi_nhds]; intro j
    rcases eq_or_ne j j₀ with rfl | hne_j
    · simpa [Pi.single_eq_same] using hlim_j₀
    · rw [Pi.single_eq_of_ne hne_j]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hlim_j₀)
        ((eventually_ge_atTop 0).mono fun t ht ↦ (hsol.prob t ht).nonneg j)
        ((eventually_ge_atTop 0).mono fun t ht ↦ ?_)
      have hprob := hsol.prob t ht; have hsum1 := hprob.sum_eq_one
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at hsum1
      linarith [Finset.single_le_sum (fun m _ ↦ hprob.nonneg m)
        (Finset.mem_erase.mpr ⟨hne_j, Finset.mem_univ j⟩)]
  exact ⟨hrate1, hrate_gt, hlim⟩

/-- Section 5.1 (L1326–1352) concrete convergence-rate bounds on `Fin 4` with `κ = 1` and
`ρ 0 = ![0.5, 0.3, 0.15, 0.05]` for `α = 1`, `α = 2`, and `α = 3`. -/
theorem completeFirstOrder_section5_1_rates :
    (∀ {ρ : ℝ → Fin 4 → ℝ}, SolvesCompleteFirstOrder 1 (minPowWeight 1) ρ →
      ρ 0 = ![0.5, 0.3, 0.15, 0.05] → ∀ t ≥ 0,
        (0.5 : ℝ) * Real.exp (-3 * t) ≤ 1 - ρ t 0 ∧
          1 - ρ t 0 ≤ (0.5 : ℝ) * Real.exp (-0.2 * t)) ∧
    (∀ {ρ : ℝ → Fin 4 → ℝ}, SolvesCompleteFirstOrder 1 (minPowWeight 2) ρ →
      ρ 0 = ![0.5, 0.3, 0.15, 0.05] → ∀ t ≥ 0,
        (2 + 3 * t)⁻¹ ≤ 1 - ρ t 0 ∧ 1 - ρ t 0 ≤ (2 + ((0.2 : ℝ) / 3) * t)⁻¹) ∧
    (∀ {ρ : ℝ → Fin 4 → ℝ}, SolvesCompleteFirstOrder 1 (minPowWeight 3) ρ →
      ρ 0 = ![0.5, 0.3, 0.15, 0.05] → ∀ t ≥ 0,
        (4 + 6 * t) ^ (-(1 / 2 : ℝ)) ≤ 1 - ρ t 0 ∧
          1 - ρ t 0 ≤ (4 + 2 * ((0.2 : ℝ) / 9) * t) ^ (-(1 / 2 : ℝ))) := by
  have hne : (Finset.univ.erase (0 : Fin 4)).Nonempty := ⟨1, by decide⟩
  have hsup0 : (Finset.univ.erase (0 : Fin 4)).sup' hne
      (fun k ↦ (![(0.5 : ℝ), 0.3, 0.15, 0.05] : Fin 4 → ℝ) k) = 0.3 :=
    le_antisymm (Finset.sup'_le hne _ fun k hk ↦ by fin_cases k <;> simp at hk <;> norm_num)
      (Finset.le_sup' (fun k ↦ (![(0.5 : ℝ), 0.3, 0.15, 0.05] : Fin 4 → ℝ) k)
        (by decide : (1 : Fin 4) ∈ Finset.univ.erase 0))
  have hinit_all : ∀ {ρ : ℝ → Fin 4 → ℝ}, ρ 0 = ![0.5, 0.3, 0.15, 0.05] →
      (∀ j ≠ (0 : Fin 4), ρ 0 j < ρ 0 0) ∧ ρ 0 0 < 1 ∧
      ρ 0 0 - (Finset.univ.erase (0 : Fin 4)).sup' hne (fun k ↦ ρ 0 k) = 0.2 ∧
      1 - ρ 0 0 = 0.5 := fun {ρ} h0 ↦
    ⟨fun j hj ↦ by rw [h0]; fin_cases j <;> simp at hj <;> norm_num, by rw [h0]; norm_num,
      by rw [show (Finset.univ.erase (0 : Fin 4)).sup' hne (fun k ↦ ρ 0 k) = 0.3
        by simpa [h0] using hsup0, h0]; norm_num, by rw [h0]; norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hsol h0 t ht; obtain ⟨hi, hlt1, hg₀, h1ρ⟩ := hinit_all h0
    have h := (completeFirstOrder_minPow_rates zero_lt_one le_rfl hsol hne hi hlt1).1 rfl t ht
    rw [hg₀, h1ρ, Fintype.card_fin] at h
    norm_num [sub_self, Real.rpow_zero] at h ⊢; exact h
  · intro ρ hsol h0 t ht; obtain ⟨hi, hlt1, hg₀, h1ρ⟩ := hinit_all h0
    have h := (completeFirstOrder_minPow_rates zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
      hsol hne hi hlt1).2.1 (by norm_num : (1 : ℝ) < 2) t ht
    rw [show (1 : ℝ) * (ρ 0 0 - (Finset.univ.erase 0).sup' hne (fun k ↦ ρ 0 k)) *
        ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) ^ (1 - (2 : ℝ)) = (0.2 : ℝ) / 3 by
          rw [hg₀, Fintype.card_fin]; norm_num [show (3 : ℝ) ^ (-1 : ℝ) = 1 / 3 by norm_num],
      show (1 : ℝ) * ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) = 3 by norm_num,
      show (1 - ρ 0 0) ^ (1 - (2 : ℝ)) = 2 by
        rw [h1ρ]; norm_num [show (0.5 : ℝ) ^ (-1 : ℝ) = 2 by norm_num]] at h
    norm_num [Real.rpow_neg_one] at h ⊢; exact h
  · intro ρ hsol h0 t ht; obtain ⟨hi, hlt1, hg₀, h1ρ⟩ := hinit_all h0
    have h := (completeFirstOrder_minPow_rates zero_lt_one (by norm_num : (1 : ℝ) ≤ 3)
      hsol hne hi hlt1).2.1 (by norm_num : (1 : ℝ) < 3) t ht
    rw [show (1 : ℝ) * (ρ 0 0 - (Finset.univ.erase 0).sup' hne (fun k ↦ ρ 0 k)) *
        ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) ^ (1 - (3 : ℝ)) = (0.2 : ℝ) / 9 by
          rw [hg₀, Fintype.card_fin]; norm_num [show (3 : ℝ) ^ (-2 : ℝ) = 1 / 9 by norm_num],
      show (1 : ℝ) * ((Fintype.card (Fin 4) - 1 : ℕ) : ℝ) = 3 by norm_num,
      show (1 - ρ 0 0) ^ (1 - (3 : ℝ)) = 4 by
        rw [h1ρ]; norm_num [show (0.5 : ℝ) ^ (-2 : ℝ) = 4 by norm_num]] at h
    norm_num at h ⊢; exact h

/-- Global-in-time existence on the probability simplex for `SolvesCompleteFirstOrder` with
power weight `minPowWeight α` (`1 ≤ α`). -/
theorem exists_solvesCompleteFirstOrder_minPowWeight {V : Type*} [Fintype V]
    (κ : ℝ) {α : ℝ} (hα : 1 ≤ α) {ρ₀ : V → ℝ} (hρ₀ : ProbabilityTheory.IsProbDist ρ₀) :
    ∃ ρ : ℝ → V → ℝ, SolvesCompleteFirstOrder κ (minPowWeight α) ρ ∧ ρ 0 = ρ₀ :=
  exists_solvesCompleteFirstOrder κ (isMinIncreasingWeight_minPowWeight hα).toIsEdgeWeight hρ₀

/-- Non-vacuity witness for `completeFirstOrder_section5_1_rates`: global solutions on `Fin 4`
starting at `![0.5, 0.3, 0.15, 0.05]` exist for `α = 1, 2, 3` and satisfy the explicit Section 5.1
rate bounds for all `t ≥ 0`. -/
theorem completeFirstOrder_section5_1_nonvacuity :
    ∃ ρ₁ ρ₂ ρ₃ : ℝ → Fin 4 → ℝ,
      SolvesCompleteFirstOrder 1 (minPowWeight 1) ρ₁ ∧
      SolvesCompleteFirstOrder 1 (minPowWeight 2) ρ₂ ∧
      SolvesCompleteFirstOrder 1 (minPowWeight 3) ρ₃ ∧
      ρ₁ 0 = ![0.5, 0.3, 0.15, 0.05] ∧
      ρ₂ 0 = ![0.5, 0.3, 0.15, 0.05] ∧
      ρ₃ 0 = ![0.5, 0.3, 0.15, 0.05] ∧
      (∀ t ≥ 0, (0.5 : ℝ) * Real.exp (-3 * t) ≤ 1 - ρ₁ t 0 ∧
        1 - ρ₁ t 0 ≤ (0.5 : ℝ) * Real.exp (-0.2 * t)) ∧
      (∀ t ≥ 0, (2 + 3 * t)⁻¹ ≤ 1 - ρ₂ t 0 ∧
        1 - ρ₂ t 0 ≤ (2 + ((0.2 : ℝ) / 3) * t)⁻¹) ∧
      (∀ t ≥ 0, (4 + 6 * t) ^ (-(1 / 2 : ℝ)) ≤ 1 - ρ₃ t 0 ∧
        1 - ρ₃ t 0 ≤ (4 + 2 * ((0.2 : ℝ) / 9) * t) ^ (-(1 / 2 : ℝ))) := by
  have hρ₀ : ProbabilityTheory.IsProbDist (![(0.5 : ℝ), 0.3, 0.15, 0.05]) := by
    rw [ProbabilityTheory.isProbDist_iff, Fin.sum_univ_four]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
  obtain ⟨ρ₁, hsol₁, h0₁⟩ := exists_solvesCompleteFirstOrder_minPowWeight 1 le_rfl hρ₀
  obtain ⟨ρ₂, hsol₂, h0₂⟩ :=
    exists_solvesCompleteFirstOrder_minPowWeight 1 (by norm_num : (1 : ℝ) ≤ 2) hρ₀
  obtain ⟨ρ₃, hsol₃, h0₃⟩ :=
    exists_solvesCompleteFirstOrder_minPowWeight 1 (by norm_num : (1 : ℝ) ≤ 3) hρ₀
  exact ⟨ρ₁, ρ₂, ρ₃, hsol₁, hsol₂, hsol₃, h0₁, h0₂, h0₃,
    completeFirstOrder_section5_1_rates.1 hsol₁ h0₁,
    completeFirstOrder_section5_1_rates.2.1 hsol₂ h0₂,
    completeFirstOrder_section5_1_rates.2.2 hsol₃ h0₃⟩

end ConvergenceRates

end Papers.arxiv_2203_00142
