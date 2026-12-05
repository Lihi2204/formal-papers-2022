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

public import Papers.arxiv_2203_00142.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# General-Graph First-Order Kuramoto Dynamics and Proposition 3.2

Formalization of the general-graph first-order Kuramoto analysis in Section 3.2 (`\eqref{F-12}`–
`\eqref{F-14}`) and the repaired Proposition 3.2 with its erratum counterexample on `K_2` of
`arXiv:2203.00142v1` (*Mean field Kuramoto models on graphs* by Wuchen Li and Hansol Park) under
standard Lean axioms. (The `C_4` bipolar counterexample and Section 5.2 Examples 5.1–5.3 live in
`Papers.arxiv_2203_00142.FirstOrderExamples`.)

## Main declarations

* `Papers.arxiv_2203_00142.hasDerivAt_sum_sq_graphFirstOrder`,
  `Papers.arxiv_2203_00142.tendsto_edge_dissipation_zero_graphFirstOrder`,
  `Papers.arxiv_2203_00142.tendsto_min_abs_sub_min_zero_graphFirstOrder`,
  `Papers.arxiv_2203_00142.tendsto_deriv_zero_graphFirstOrder`,
  `Papers.arxiv_2203_00142.limit_mem_graphEquilibriumSet`: general-graph energy identity,
  Barbalat dissipation decay, derivative vanishing, and equilibrium dichotomy (`\eqref{F-14}`).
* `Papers.arxiv_2203_00142.solvesDiscreteHamiltonian_adjIndicator_iff`,
  `Papers.arxiv_2203_00142.prop3_2_erratum_counterexample`,
  `Papers.arxiv_2203_00142.prop3_2_repaired_reduction`,
  `Papers.arxiv_2203_00142.prop3_2_repaired`: verified `K_2` counterexample to literal
  Proposition  and repaired reduction from `SolvesDiscreteHamiltonian` under the
  missing initial gradient-flow condition `S_j(0) = -∂_j ℱ(ρ(0))`.
* `Papers.arxiv_2203_00142.exists_solvesGraphFirstOrder_of_lipschitzOn`,
  `Papers.arxiv_2203_00142.exists_solvesGraphFirstOrder`,
  `Papers.arxiv_2203_00142.exists_solvesCompleteFirstOrder`,
  `Papers.arxiv_2203_00142.prop3_2_repaired_nonvacuity`: global-in-time existence on the
  probability simplex and non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2203_00142

open Set Filter Topology ProbabilityTheory
open scoped BigOperators

section GeneralGraphBarbalat

private lemma sum_neighbor_swap_fg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ) :
    (∑ i : V, ∑ l ∈ G.neighborFinset i, f i l) =
      ∑ l : V, ∑ i ∈ G.neighborFinset l, f i l := by
  classical
  simp only [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1⟩) (fun x ↦ ⟨x.2, x.1⟩)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_univ, SimpleGraph.mem_neighborFinset,
      true_and] at hx ⊢
    exact hx.symm
  · simp only [Finset.mem_sigma, Finset.mem_univ, SimpleGraph.mem_neighborFinset,
      true_and] at hx ⊢
    exact hx.symm

/-- Energy identity for `SolvesGraphFirstOrder G κ θ ρ` with symmetric edge weight `θ`:
`d/dt (∑ j, ρ_j²) = κ * ∑ i, ∑ l ∈ G.neighborFinset i, θ(ρ_i, ρ_l) * (ρ_i - ρ_l)²`. -/
theorem hasDerivAt_sum_sq_graphFirstOrder {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℝ} {θ : ℝ → ℝ → ℝ} {ρ : ℝ → V → ℝ}
    (hθsym : ∀ x y, θ x y = θ y x) (hsol : SolvesGraphFirstOrder G κ θ ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ ∑ j : V, ρ s j ^ 2)
      (κ * ∑ i : V, ∑ l ∈ G.neighborFinset i, θ (ρ t i) (ρ t l) * (ρ t i - ρ t l) ^ 2) t := by
  have hterm : ∀ j : V, HasDerivAt (fun s ↦ ρ s j ^ 2)
      (2 * ρ t j * (κ * ∑ l ∈ G.neighborFinset j, θ (ρ t j) (ρ t l) * (ρ t j - ρ t l))) t := by
    intro j
    have hpow := (hsol.deriv t ht j).pow 2
    refine hpow.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  refine (HasDerivAt.fun_sum fun j _ ↦ hterm j).congr_deriv ?_
  have hswap : (∑ i : V, ∑ l ∈ G.neighborFinset i, θ (ρ t i) (ρ t l) * ρ t i * (ρ t i - ρ t l)) =
      -∑ i : V, ∑ l ∈ G.neighborFinset i, θ (ρ t i) (ρ t l) * ρ t l * (ρ t i - ρ t l) := by
    rw [sum_neighbor_swap_fg G, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hθsym (ρ t i) (ρ t l)]
    ring
  have h2 : 2 * (∑ i : V, ∑ l ∈ G.neighborFinset i,
        θ (ρ t i) (ρ t l) * ρ t i * (ρ t i - ρ t l)) =
      ∑ i : V, ∑ l ∈ G.neighborFinset i, θ (ρ t i) (ρ t l) * (ρ t i - ρ t l) ^ 2 := by
    have hdiff : (∑ i : V, ∑ l ∈ G.neighborFinset i, θ (ρ t i) (ρ t l) * (ρ t i - ρ t l) ^ 2) =
        (∑ i : V, ∑ l ∈ G.neighborFinset i, θ (ρ t i) (ρ t l) * ρ t i * (ρ t i - ρ t l)) -
        (∑ i : V, ∑ l ∈ G.neighborFinset i, θ (ρ t i) (ρ t l) * ρ t l * (ρ t i - ρ t l)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    linarith
  have hmul : (∑ j : V, 2 * ρ t j *
        (κ * ∑ l ∈ G.neighborFinset j, θ (ρ t j) (ρ t l) * (ρ t j - ρ t l))) =
      κ * (2 * ∑ i : V, ∑ l ∈ G.neighborFinset i,
        θ (ρ t i) (ρ t l) * ρ t i * (ρ t i - ρ t l)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hmul, h2]

private lemma edgeWeight_bound_on_simplex {θ : ℝ → ℝ → ℝ} (hθ : IsEdgeWeight θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |θ x y| ≤ M := by
  rcases hθ.lipschitz with ⟨K, hK⟩
  let M : ℝ := |θ 0 0| + (K : ℝ)
  refine ⟨M, by positivity, fun x hx y hy ↦ ?_⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hdist := hK.dist_le_mul (x := (x, y)) (y := (0, 0)) ⟨hx, hy⟩ h00
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero] at hdist
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hy1 : |y| ≤ 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  calc |θ x y| ≤ |θ x y - θ 0 0| + |θ 0 0| := by
        simpa only [sub_add_cancel] using abs_add_le (θ x y - θ 0 0) (θ 0 0)
    _ ≤ (K : ℝ) * max |x| |y| + |θ 0 0| := add_le_add hdist le_rfl
    _ ≤ (K : ℝ) * 1 + |θ 0 0| :=
        add_le_add (mul_le_mul_of_nonneg_left (max_le hx1 hy1) K.coe_nonneg) le_rfl
    _ = M := by dsimp [M]; ring

private lemma graphFirstOrder_lipschitzOn_Ici {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℝ} {θ : ℝ → ℝ → ℝ} {ρ : ℝ → V → ℝ}
    (hθ : IsEdgeWeight θ) (hsol : SolvesGraphFirstOrder G κ θ ρ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ≥ 0, ∀ t ≥ 0, ∀ j : V, |ρ t j - ρ s j| ≤ L * |t - s| := by
  obtain ⟨M, hM, hθ_bd⟩ := edgeWeight_bound_on_simplex hθ
  let L : ℝ := |κ| * (Fintype.card V : ℝ) * M
  have hL : 0 ≤ L := by positivity
  refine ⟨L, hL, fun s hs t ht j ↦ ?_⟩
  have hbd : ∀ u ∈ Ici (0 : ℝ),
      ‖κ * ∑ l ∈ G.neighborFinset j, θ (ρ u j) (ρ u l) * (ρ u j - ρ u l)‖ ≤ L := by
    intro u hu
    have hprob := hsol.prob u hu
    have hdiff_bd : ∀ l : V, |ρ u j - ρ u l| ≤ 1 := fun l ↦ by
      have hj_m := hprob.mem_Icc j
      have hl_m := hprob.mem_Icc l
      exact abs_le.mpr ⟨by linarith [hj_m.1, hl_m.2], by linarith [hj_m.2, hl_m.1]⟩
    rw [Real.norm_eq_abs, abs_mul]
    calc |κ| * |∑ l ∈ G.neighborFinset j, θ (ρ u j) (ρ u l) * (ρ u j - ρ u l)|
        ≤ |κ| * ∑ l ∈ G.neighborFinset j, |θ (ρ u j) (ρ u l) * (ρ u j - ρ u l)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg κ)
      _ ≤ |κ| * ∑ _l ∈ G.neighborFinset j, M := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (abs_nonneg κ)
          rw [abs_mul]
          calc |θ (ρ u j) (ρ u l)| * |ρ u j - ρ u l| ≤ M * 1 :=
                mul_le_mul (hθ_bd _ (hprob.mem_Icc j) _ (hprob.mem_Icc l)) (hdiff_bd l)
                  (abs_nonneg _) hM
            _ = M := mul_one M
      _ ≤ |κ| * ((Fintype.card V : ℝ) * M) := by
          gcongr
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (G.neighborFinset j).card_le_univ) hM
      _ = L := by dsimp [L]; ring
  have hmv := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ ρ u j) (fun u hu ↦ (hsol.deriv u hu j).hasDerivWithinAt) hbd hs ht
  simpa only [Real.norm_eq_abs] using hmv

/-- Barbalat dissipation limit (`\eqref{F-13}`, L632–639) for general graphs: for `κ > 0` and
`IsEdgeWeight θ`, the total dissipation converges to `0`, and hence for every edge `G.Adj j l`,
`θ(ρ_j(t), ρ_l(t)) * (ρ_j(t) - ρ_l(t))² → 0`. -/
theorem tendsto_edge_dissipation_zero_graphFirstOrder {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℝ} (hκ : 0 < κ) {θ : ℝ → ℝ → ℝ}
    (hθ : IsEdgeWeight θ) {ρ : ℝ → V → ℝ} (hsol : SolvesGraphFirstOrder G κ θ ρ) :
    Tendsto (fun t ↦ ∑ i : V, ∑ l ∈ G.neighborFinset i,
        θ (ρ t i) (ρ t l) * (ρ t i - ρ t l) ^ 2) atTop (𝓝 0) ∧
      ∀ j l : V, G.Adj j l →
        Tendsto (fun t ↦ θ (ρ t j) (ρ t l) * (ρ t j - ρ t l) ^ 2) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ ∑ i : V, ρ t i ^ 2
  let g' : ℝ → ℝ := fun t ↦
    κ * ∑ i : V, ∑ l ∈ G.neighborFinset i, θ (ρ t i) (ρ t l) * (ρ t i - ρ t l) ^ 2
  have hg_deriv : ∀ t ≥ 0, HasDerivAt g (g' t) t :=
    fun t ht ↦ hasDerivAt_sum_sq_graphFirstOrder G hθ.symm hsol ht
  have hg_mono : MonotoneOn g (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ mul_nonneg hκ.le (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hθ.nonneg _ _ ((hsol.prob t (interior_subset ht)).nonneg i)
        ((hsol.prob t (interior_subset ht)).nonneg l)) (sq_nonneg _)))
  have hg_le_one : ∀ t ≥ 0, g t ≤ 1 := fun t ht ↦ by
    calc g t = ∑ i : V, ρ t i ^ 2 := rfl
      _ ≤ ∑ i : V, ρ t i := Finset.sum_le_sum fun i _ ↦ by
          have hm := (hsol.prob t ht).mem_Icc i
          nlinarith [hm.1, hm.2]
      _ = 1 := (hsol.prob t ht).sum_eq_one
  let L : ℝ := sSup (g '' Ici 0)
  have hS_ne : (g '' Ici 0).Nonempty := ⟨g 0, 0, le_rfl, rfl⟩
  have hS_bdd : BddAbove (g '' Ici 0) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact hg_le_one t ht⟩
  have hg_lim : Tendsto g atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨_, ⟨T, hT, rfl⟩, hTL⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self L hε)
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have hgt_le : g t ≤ L := le_csSup hS_bdd ⟨t, ht0, rfl⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt_le)]
    linarith [hg_mono hT ht0 ((le_max_left T 0).trans ht)]
  obtain ⟨L_lip, _, hLip⟩ := graphFirstOrder_lipschitzOn_Ici G hθ hsol
  let Kbox : Set (V → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1
  have hKbox_compact : IsCompact Kbox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let Φ : (V → ℝ) → ℝ := fun η ↦
    κ * ∑ i : V, ∑ l ∈ G.neighborFinset i, θ (η i) (η l) * (η i - η l) ^ 2
  have hΦ_cont : ContinuousOn Φ Kbox := continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
    continuousOn_finsetSum _ fun l _ ↦
      (hθ.continuous.comp (s := Kbox)
        ((continuous_apply i).prodMk (continuous_apply l)).continuousOn
        fun η hη ↦ ⟨hη i (mem_univ _), hη l (mem_univ _)⟩).mul
        (((continuous_apply i).sub (continuous_apply l)).pow 2).continuousOn)
  have hΦ_uc : UniformContinuousOn Φ Kbox :=
    hKbox_compact.uniformContinuousOn_of_continuous hΦ_cont
  have hρ_uc : UniformContinuousOn ρ (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε / (L_lip + 1), by positivity, fun s hs t ht hdist ↦ ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq] at hdist ⊢
    calc |ρ s i - ρ t i| ≤ L_lip * |s - t| := hLip t ht s hs i
      _ ≤ L_lip * (ε / (L_lip + 1)) := by
          gcongr
      _ < (L_lip + 1) * (ε / (L_lip + 1)) := by
          have hpos : 0 < ε / (L_lip + 1) := by positivity
          nlinarith
      _ = ε := by field_simp
  have hg'_uc : UniformContinuousOn g' (Ici 0) :=
    hΦ_uc.comp hρ_uc (fun t ht i _ ↦ (hsol.prob t ht).mem_Icc i)
  have hg'_zero : Tendsto g' atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt hg_lim hg_deriv hg'_uc
  have hsum_zero : Tendsto (fun t ↦ ∑ i : V, ∑ l ∈ G.neighborFinset i,
      θ (ρ t i) (ρ t l) * (ρ t i - ρ t l) ^ 2) atTop (𝓝 0) := by
    have h1 := hg'_zero.const_mul κ⁻¹
    simpa [g', hκ.ne'] using h1
  refine ⟨hsum_zero, fun j l hadj ↦ ?_⟩
  have hnonneg : ∀ t ≥ 0, 0 ≤ θ (ρ t j) (ρ t l) * (ρ t j - ρ t l) ^ 2 := fun t ht ↦
    mul_nonneg (hθ.nonneg _ _ ((hsol.prob t ht).nonneg j) ((hsol.prob t ht).nonneg l))
      (sq_nonneg _)
  have hle_sum : ∀ᶠ t in atTop,
      θ (ρ t j) (ρ t l) * (ρ t j - ρ t l) ^ 2 ≤
        ∑ i : V, ∑ m ∈ G.neighborFinset i, θ (ρ t i) (ρ t m) * (ρ t i - ρ t m) ^ 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hl_mem : l ∈ G.neighborFinset j := (SimpleGraph.mem_neighborFinset G j l).mpr hadj
    have hinner : θ (ρ t j) (ρ t l) * (ρ t j - ρ t l) ^ 2 ≤
        ∑ m ∈ G.neighborFinset j, θ (ρ t j) (ρ t m) * (ρ t j - ρ t m) ^ 2 :=
      Finset.single_le_sum (fun m _ ↦ mul_nonneg
        (hθ.nonneg _ _ ((hsol.prob t ht).nonneg j) ((hsol.prob t ht).nonneg m))
        (sq_nonneg (ρ t j - ρ t m))) hl_mem
    exact hinner.trans (Finset.single_le_sum
      (f := fun i ↦ ∑ m ∈ G.neighborFinset i, θ (ρ t i) (ρ t m) * (ρ t i - ρ t m) ^ 2)
      (fun i _ ↦ Finset.sum_nonneg fun m _ ↦
        mul_nonneg (hθ.nonneg _ _ ((hsol.prob t ht).nonneg i) ((hsol.prob t ht).nonneg m))
          (sq_nonneg (ρ t i - ρ t m)))
      (Finset.mem_univ j))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hnonneg t ht) hle_sum

/-- Asymptotic edge-equilibrium vanishing for general graphs: along any solution of
`SolvesGraphFirstOrder G κ θ ρ` (`κ > 0`, `IsEdgeWeight θ`), for every edge `G.Adj j l`,
`min |ρ_j(t) - ρ_l(t)| (min (ρ_j(t)) (ρ_l(t))) → 0` as `t → ∞`. -/
theorem tendsto_min_abs_sub_min_zero_graphFirstOrder {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℝ} (hκ : 0 < κ) {θ : ℝ → ℝ → ℝ}
    (hθ : IsEdgeWeight θ) {ρ : ℝ → V → ℝ} (hsol : SolvesGraphFirstOrder G κ θ ρ)
    {j l : V} (hadj : G.Adj j l) :
    Tendsto (fun t ↦ min |ρ t j - ρ t l| (min (ρ t j) (ρ t l))) atTop (𝓝 0) := by
  have hdiss := (tendsto_edge_dissipation_zero_graphFirstOrder G hκ hθ hsol).2 j l hadj
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Kε : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ ε ≤ |p.1 - p.2| ∧ ε ≤ min p.1 p.2}
  have hKε_compact : IsCompact Kε := by
    have hbox : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hclosed : IsClosed Kε :=
      (isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_Icc.preimage continuous_snd).inter
          ((isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs).inter
            (isClosed_le continuous_const (continuous_fst.min continuous_snd))))
    exact hbox.of_isClosed_subset hclosed fun p hp ↦ ⟨hp.1, hp.2.1⟩
  let f : ℝ × ℝ → ℝ := fun p ↦ θ p.1 p.2 * (p.1 - p.2) ^ 2
  have hf_cont : ContinuousOn f Kε :=
    (hθ.continuous.mono (show Kε ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
      fun p hp ↦ ⟨hp.1, hp.2.1⟩)).mul
      ((continuous_fst.sub continuous_snd).pow 2).continuousOn
  have hnonneg : ∀ t ≥ 0, 0 ≤ min |ρ t j - ρ t l| (min (ρ t j) (ρ t l)) := fun t ht ↦
    le_min (abs_nonneg _) (le_min ((hsol.prob t ht).nonneg j) ((hsol.prob t ht).nonneg l))
  by_cases hne : Kε.Nonempty
  · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hKε_compact.exists_isMinOn hne hf_cont
    have hpos : 0 < f p₀ := by
      have hp1 : 0 < p₀.1 := lt_of_lt_of_le hε (hp₀_mem.2.2.2.trans (min_le_left _ _))
      have hp2 : 0 < p₀.2 := lt_of_lt_of_le hε (hp₀_mem.2.2.2.trans (min_le_right _ _))
      have hne_p : p₀.1 - p₀.2 ≠ 0 := by
        intro h0
        have habs : |p₀.1 - p₀.2| = 0 := by simp [h0]
        linarith [hp₀_mem.2.2.1]
      exact mul_pos (hθ.pos hp1 hp2) (sq_pos_of_ne_zero hne_p)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hdiss (f p₀) hpos
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have htT : T ≤ t := (le_max_left T 0).trans ht
    have hlt_f : f (ρ t j, ρ t l) < f p₀ := by
      have hd := hT t htT
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
        (hθ.nonneg _ _ ((hsol.prob t ht0).nonneg j) ((hsol.prob t ht0).nonneg l))
        (sq_nonneg _))] at hd
      exact hd
    have hnot_mem : (ρ t j, ρ t l) ∉ Kε := fun hmem ↦ by
      have hle := hp₀_min hmem
      simp only [Set.mem_ofPred_eq] at hle
      linarith
    have hlt_min : min |ρ t j - ρ t l| (min (ρ t j) (ρ t l)) < ε := by
      by_contra hge
      have hge' : ε ≤ min |ρ t j - ρ t l| (min (ρ t j) (ρ t l)) := not_lt.mp hge
      exact hnot_mem ⟨(hsol.prob t ht0).mem_Icc j, (hsol.prob t ht0).mem_Icc l,
        hge'.trans (min_le_left _ _), hge'.trans (min_le_right _ _)⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg t ht0)]
    exact hlt_min
  · refine ⟨0, fun t ht ↦ ?_⟩
    have hnot_mem : (ρ t j, ρ t l) ∉ Kε := fun hmem ↦ hne ⟨_, hmem⟩
    have hlt_min : min |ρ t j - ρ t l| (min (ρ t j) (ρ t l)) < ε := by
      by_contra hge
      have hge' : ε ≤ min |ρ t j - ρ t l| (min (ρ t j) (ρ t l)) := not_lt.mp hge
      exact hnot_mem ⟨(hsol.prob t ht).mem_Icc j, (hsol.prob t ht).mem_Icc l,
        hge'.trans (min_le_left _ _), hge'.trans (min_le_right _ _)⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg t ht)]
    exact hlt_min

/-- Along any solution of `SolvesGraphFirstOrder G κ θ ρ` (`κ > 0`, `IsEdgeWeight θ`), the
coordinate velocities `dρ_j/dt` converge to `0` as `t → ∞`. -/
theorem tendsto_deriv_zero_graphFirstOrder {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℝ} (hκ : 0 < κ) {θ : ℝ → ℝ → ℝ}
    (hθ : IsEdgeWeight θ) {ρ : ℝ → V → ℝ} (hsol : SolvesGraphFirstOrder G κ θ ρ) (j : V) :
    Tendsto (fun t ↦ κ * ∑ l ∈ G.neighborFinset j, θ (ρ t j) (ρ t l) * (ρ t j - ρ t l))
      atTop (𝓝 0) := by
  obtain ⟨M, _, hθ_bd⟩ := edgeWeight_bound_on_simplex hθ
  have hterm_zero : ∀ l ∈ G.neighborFinset j,
      Tendsto (fun t ↦ θ (ρ t j) (ρ t l) * (ρ t j - ρ t l)) atTop (𝓝 0) := by
    intro l hl
    have hadj : G.Adj j l := (SimpleGraph.mem_neighborFinset G j l).mp hl
    have hdiss := (tendsto_edge_dissipation_zero_graphFirstOrder G hκ hθ hsol).2 j l hadj
    have hsq : Tendsto (fun t ↦ M * (θ (ρ t j) (ρ t l) * (ρ t j - ρ t l) ^ 2)) atTop (𝓝 0) := by
      simpa using hdiss.const_mul M
    have hle : ∀ᶠ t in atTop,
        |θ (ρ t j) (ρ t l) * (ρ t j - ρ t l)| ^ 2 ≤
          M * (θ (ρ t j) (ρ t l) * (ρ t j - ρ t l) ^ 2) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hprob := hsol.prob t ht
      have hnn := hθ.nonneg _ _ (hprob.nonneg j) (hprob.nonneg l)
      have hleM : θ (ρ t j) (ρ t l) ≤ M := by
        calc θ (ρ t j) (ρ t l) ≤ |θ (ρ t j) (ρ t l)| := le_abs_self _
          _ ≤ M := hθ_bd _ (hprob.mem_Icc j) _ (hprob.mem_Icc l)
      calc |θ (ρ t j) (ρ t l) * (ρ t j - ρ t l)| ^ 2
          = θ (ρ t j) (ρ t l) * (θ (ρ t j) (ρ t l) * (ρ t j - ρ t l) ^ 2) := by
            rw [sq_abs]; ring
        _ ≤ M * (θ (ρ t j) (ρ t l) * (ρ t j - ρ t l) ^ 2) :=
            mul_le_mul_of_nonneg_right hleM (mul_nonneg hnn (sq_nonneg _))
    have hsq_zero : Tendsto (fun t ↦ |θ (ρ t j) (ρ t l) * (ρ t j - ρ t l)| ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hle
    have habs_zero : Tendsto (fun t ↦ |θ (ρ t j) (ρ t l) * (ρ t j - ρ t l)|) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun t ↦ √(|θ (ρ t j) (ρ t l) * (ρ t j - ρ t l)| ^ 2))
          atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero] using hsq_zero.sqrt
      exact hsqrt.congr (fun t ↦ Real.sqrt_sq (abs_nonneg _))
    rw [Metric.tendsto_atTop] at habs_zero ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := habs_zero ε hε
    refine ⟨T, fun t ht ↦ ?_⟩
    simpa [Real.dist_eq] using hT t ht
  have hsum : Tendsto (fun t ↦ ∑ l ∈ G.neighborFinset j,
      θ (ρ t j) (ρ t l) * (ρ t j - ρ t l)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (G.neighborFinset j) fun l hl ↦ hterm_zero l hl
  simpa using hsum.const_mul κ

/-- Distance to `graphEquilibriumSet G` vanishes as `t → ∞`, and if `ρ t → ρ_inf`, then
`ρ_inf ∈ graphEquilibriumSet G` and `\eqref{F-14}` holds for every edge `G.Adj j l`. -/
theorem limit_mem_graphEquilibriumSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℝ} (hκ : 0 < κ) {θ : ℝ → ℝ → ℝ}
    (hθ : IsEdgeWeight θ) {ρ : ℝ → V → ℝ} (hsol : SolvesGraphFirstOrder G κ θ ρ) :
    (∀ ε > 0, ∀ᶠ t in atTop, ∃ η ∈ graphEquilibriumSet G, ∀ i : V, |ρ t i - η i| < ε) ∧
      (∀ {ρ_inf : V → ℝ}, Tendsto ρ atTop (𝓝 ρ_inf) →
        ρ_inf ∈ graphEquilibriumSet G ∧
          ∀ j l : V, G.Adj j l →
            Tendsto (fun t ↦ ρ t j - ρ t l) atTop (𝓝 0) ∨
              Tendsto (fun t ↦ min (ρ t j) (ρ t l)) atTop (𝓝 0)) := by
  let S : Set (V → ℝ) := {η | IsProbDist η}
  have hS_nonneg_closed : IsClosed {η : V → ℝ | ∀ i : V, 0 ≤ η i} := by
    have : {η : V → ℝ | ∀ i : V, 0 ≤ η i} = ⋂ i : V, {η : V → ℝ | 0 ≤ η i} := by ext; simp
    rw [this]; exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have hS_sum_closed : IsClosed {η : V → ℝ | ∑ i : V, η i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const
  have hS_closed : IsClosed S := hS_nonneg_closed.inter hS_sum_closed
  have hS_compact : IsCompact S := ((isCompact_univ_pi fun _ : V ↦ isCompact_Icc).inter_right
    hS_sum_closed).of_isClosed_subset hS_closed fun η hη ↦ ⟨fun i _ ↦ hη.mem_Icc i, hη.sum_eq_one⟩
  let W : (V → ℝ) → ℝ := fun η ↦
    ∑ i : V, ∑ l ∈ G.neighborFinset i, θ (η i) (η l) * (η i - η l) ^ 2
  have hW_cont : ContinuousOn W S := continuousOn_finsetSum _ fun i _ ↦
    continuousOn_finsetSum _ fun l _ ↦
      (hθ.continuous.comp (s := S) ((continuous_apply i).prodMk (continuous_apply l)).continuousOn
        fun η hη ↦ ⟨hη.mem_Icc i, hη.mem_Icc l⟩).mul
        (((continuous_apply i).sub (continuous_apply l)).pow 2).continuousOn
  have hW_nonneg : ∀ η ∈ S, 0 ≤ W η := fun η hη ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hθ.nonneg _ _ (hη.nonneg i) (hη.nonneg l)) (sq_nonneg _)
  have hW_zero_iff : ∀ η ∈ S, W η = 0 ↔ η ∈ graphEquilibriumSet G := by
    intro η hη
    rw [graphEquilibriumSet_def]
    refine ⟨fun hW0 ↦ ⟨hη, fun j l hadj ↦ ?_⟩, fun ⟨_, hadj⟩ ↦ ?_⟩
    · have hterm_nn : ∀ a b : V, 0 ≤ θ (η a) (η b) * (η a - η b) ^ 2 := fun a b ↦
        mul_nonneg (hθ.nonneg _ _ (hη.nonneg a) (hη.nonneg b)) (sq_nonneg _)
      have hsum_j : ∑ m ∈ G.neighborFinset j, θ (η j) (η m) * (η j - η m) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ hterm_nn a b).mp hW0 j (Finset.mem_univ j)
      have hjl_0 : θ (η j) (η l) * (η j - η l) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hterm_nn j b).mp hsum_j l
          ((SimpleGraph.mem_neighborFinset G j l).mpr hadj)
      rcases mul_eq_zero.mp hjl_0 with hθ0 | hsq0
      · right
        rw [hθ.eq_zero_iff (η j) (η l) (hη.nonneg j) (hη.nonneg l)] at hθ0
        rcases hθ0 with hj0 | hl0
        · rw [hj0, min_eq_left (hη.nonneg l)]
        · rw [hl0, min_eq_right (hη.nonneg j)]
      · left; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
      rcases hadj j l ((SimpleGraph.mem_neighborFinset G j l).mp hl) with heq | hmin
      · simp [heq]
      · have h0 : η j = 0 ∨ η l = 0 := by
          rcases min_cases (η j) (η l) with ⟨h, _⟩ | ⟨h, _⟩
          · left; linarith
          · right; linarith
        have hθ0 : θ (η j) (η l) = 0 :=
          (hθ.eq_zero_iff (η j) (η l) (hη.nonneg j) (hη.nonneg l)).mpr h0
        simp [hθ0]
  have hW_tendsto : Tendsto (fun t ↦ W (ρ t)) atTop (𝓝 0) :=
    (tendsto_edge_dissipation_zero_graphFirstOrder G hκ hθ hsol).1
  have hnear : ∀ ε > 0, ∀ᶠ t in atTop,
      ∃ η ∈ graphEquilibriumSet G, ∀ i : V, |ρ t i - η i| < ε := by
    intro ε hε
    let U : Set (V → ℝ) := ⋃ η ∈ graphEquilibriumSet G, {x | ∀ i : V, |x i - η i| < ε}
    have hU_open : IsOpen U := by
      refine isOpen_biUnion fun η _ ↦ ?_
      have heq : {x : V → ℝ | ∀ i : V, |x i - η i| < ε} =
          ⋂ i : V, {x : V → ℝ | |x i - η i| < ε} := by ext x; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
    let K_off : Set (V → ℝ) := S \ U
    have hK_off_compact : IsCompact K_off := hS_compact.diff hU_open
    by_cases hne_off : K_off.Nonempty
    · obtain ⟨η_min, hη_min_mem, hη_min_le⟩ :=
        hK_off_compact.exists_isMinOn hne_off (hW_cont.mono sdiff_subset)
      have hpos_min : 0 < W η_min := by
        have hnn := hW_nonneg η_min hη_min_mem.1
        have hne0 : W η_min ≠ 0 := fun h0 ↦
          hη_min_mem.2 (mem_biUnion ((hW_zero_iff η_min hη_min_mem.1).mp h0)
            fun i ↦ by simp [hε])
        exact lt_of_le_of_ne hnn hne0.symm
      have hev_lt : ∀ᶠ t in atTop, W (ρ t) < W η_min := hW_tendsto (Iio_mem_nhds hpos_min)
      filter_upwards [eventually_ge_atTop (0 : ℝ), hev_lt] with t ht hW_lt
      have hρU : ρ t ∈ U := by
        by_contra hnotU
        have hle := hη_min_le ⟨hsol.prob t ht, hnotU⟩
        simp only [Set.mem_ofPred_eq] at hle
        linarith
      simpa [U] using hρU
    · rw [Set.not_nonempty_iff_eq_empty] at hne_off
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hρU : ρ t ∈ U := by
        by_contra hnotU
        have hmem : ρ t ∈ K_off := ⟨hsol.prob t ht, hnotU⟩
        rw [hne_off] at hmem
        exact hmem
      simpa [U] using hρU
  refine ⟨hnear, fun {ρ_inf} hlim ↦ ?_⟩
  have hρ_inf_S : ρ_inf ∈ S :=
    hS_closed.mem_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hsol.prob t ht)
  have hW_lim : Tendsto (fun t ↦ W (ρ t)) atTop (𝓝 (W ρ_inf)) :=
    (hW_cont ρ_inf hρ_inf_S).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hsol.prob t ht))
  have hW0 : W ρ_inf = 0 := tendsto_nhds_unique hW_lim hW_tendsto
  have hρ_inf_eq : ρ_inf ∈ graphEquilibriumSet G := (hW_zero_iff ρ_inf hρ_inf_S).mp hW0
  refine ⟨hρ_inf_eq, fun j l hadj ↦ ?_⟩
  rw [graphEquilibriumSet_def] at hρ_inf_eq
  have hj : Tendsto (fun t ↦ ρ t j) atTop (𝓝 (ρ_inf j)) := (tendsto_pi_nhds.mp hlim) j
  have hl : Tendsto (fun t ↦ ρ t l) atTop (𝓝 (ρ_inf l)) := (tendsto_pi_nhds.mp hlim) l
  rcases hρ_inf_eq.2 j l hadj with heq | hmin
  · left; simpa [heq] using hj.sub hl
  · right; simpa [hmin] using hj.min hl

end GeneralGraphBarbalat

section Proposition32

/-- Congruence for `SolvesDiscreteHamiltonian`: replacing the indicator weight `if G.Adj j l then 1
else 0` from `\eqref{F-12-0}` with `fun _ _ ↦ 1` yields an equivalent predicate. -/
theorem solvesDiscreteHamiltonian_adjIndicator_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ → ℝ → ℝ} {F : (V → ℝ) → ℝ}
    {ρ S : ℝ → V → ℝ} :
    SolvesDiscreteHamiltonian G (fun j l ↦ if G.Adj j l then (1 : ℝ) else 0) θ F ρ S ↔
      SolvesDiscreteHamiltonian G (fun _ _ ↦ 1) θ F ρ S := by
  have hV_eq : (fun η : V → ℝ ↦ (1 / 2 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
      ((if G.Adj k l then (1 : ℝ) else 0) / 2) *
        (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l)) =
      (fun η : V → ℝ ↦ (1 / 2 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
        ((1 : ℝ) / 2) * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l)) := by
    ext η
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ((SimpleGraph.mem_neighborFinset G k l).mp hl) h]
  have hrho_eq : ∀ t j,
      (∑ l ∈ G.neighborFinset j,
        (if G.Adj j l then (1 : ℝ) else 0) * (S t j - S t l) * θ (ρ t j) (ρ t l)) =
      ∑ l ∈ G.neighborFinset j, (1 : ℝ) * (S t j - S t l) * θ (ρ t j) (ρ t l) := by
    intro t j
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ((SimpleGraph.mem_neighborFinset G j l).mp hl) h]
  have hS_eq : ∀ t j,
      (∑ l ∈ G.neighborFinset j,
        (if G.Adj j l then (1 : ℝ) else 0) * (S t j - S t l) ^ 2 *
          partialTheta1 θ (ρ t j) (ρ t l)) =
      ∑ l ∈ G.neighborFinset j,
        (1 : ℝ) * (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l) := by
    intro t j
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ((SimpleGraph.mem_neighborFinset G j l).mp hl) h]
  constructor
  · intro h
    refine ⟨fun t ht j ↦ ?_, fun t ht j ↦ ?_⟩
    · rw [← hrho_eq t j]; exact h.deriv_rho t ht j
    · rw [← hS_eq t j, ← hV_eq]; exact h.deriv_S t ht j
  · intro h
    refine ⟨fun t ht j ↦ ?_, fun t ht j ↦ ?_⟩
    · rw [hrho_eq t j]; exact h.deriv_rho t ht j
    · rw [hS_eq t j, hV_eq]; exact h.deriv_S t ht j

/-- Verified `K_2` counterexample to literal Proposition  (L680–682): without the
gradient-flow initial condition `S_j(0) = -∂_j ℱ(ρ(0))`, `(ρ(t), S(t)) = ((5/6, 1/6), (t/9, t/9))`
solves `SolvesDiscreteHamiltonian (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) (minPowWeight 1)
(kuramotoGraphPotential 1 1) ρ S` with `IsProbDist (ρ t)`, yet violates `\eqref{F-14}`. -/
theorem prop3_2_erratum_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let θ : ℝ → ℝ → ℝ := minPowWeight 1
    let F : (Fin 2 → ℝ) → ℝ := kuramotoGraphPotential 1 1
    let ρ : ℝ → Fin 2 → ℝ := fun _ ↦ ![5 / 6, 1 / 6]
    let S : ℝ → Fin 2 → ℝ := fun t ↦ ![t / 9, t / 9]
    SolvesDiscreteHamiltonian G (fun _ _ ↦ 1) θ F ρ S ∧
      (∀ t ≥ 0, IsProbDist (ρ t)) ∧ IsMinIncreasingWeight θ ∧ G.Adj 0 1 ∧
      ¬ Tendsto (fun t ↦ ρ t 0 - ρ t 1) atTop (𝓝 0) ∧
      ¬ Tendsto (fun t ↦ min (ρ t 0) (ρ t 1)) atTop (𝓝 0) ∧
      ∀ t, ρ t ∉ graphEquilibriumSet G := by
  intro G θ F ρ S
  have hprob : ∀ t ≥ 0, IsProbDist (ρ t) := by
    intro t _
    rw [isProbDist_iff, Fin.sum_univ_two]
    refine ⟨fun i ↦ ?_, by norm_num [ρ]⟩
    fin_cases i <;> norm_num [ρ]
  have hderiv_rho : ∀ t ≥ 0, ∀ j : Fin 2,
      HasDerivAt (fun s ↦ ρ s j)
        (∑ l ∈ G.neighborFinset j,
          (1 : ℝ) * (S t j - S t l) * θ (ρ t j) (ρ t l)) t := by
    intro t _ j
    have hS0 : ∀ l : Fin 2, S t j - S t l = 0 := by
      intro l; fin_cases j <;> fin_cases l <;> simp [S]
    have hsum0 : (∑ l ∈ G.neighborFinset j,
        (1 : ℝ) * (S t j - S t l) * θ (ρ t j) (ρ t l)) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ by rw [hS0 l]; ring
    rw [hsum0]
    exact hasDerivAt_const t (ρ t j)
  have hV_partial : ∀ j : Fin 2,
      partialDeriv (fun η : Fin 2 → ℝ ↦
        (1 / 2 : ℝ) * ∑ k : Fin 2, ∑ l ∈ G.neighborFinset k,
          ((1 : ℝ) / 2) * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l))
        ![5 / 6, 1 / 6] j = 1 / 9 := by
    intro j
    let V : (Fin 2 → ℝ) → ℝ := fun η ↦
      (1 / 2 : ℝ) * ∑ k : Fin 2, ∑ l ∈ G.neighborFinset k,
        ((1 : ℝ) / 2) * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l)
    let V0 : (Fin 2 → ℝ) → ℝ := fun η ↦ (1 / 2 : ℝ) * (η 0 - η 1) ^ 2 * η 1
    let U : Set (Fin 2 → ℝ) := {η | η 1 < η 0 ∧ 0 < η 1}
    have hU_open : IsOpen U :=
      (isOpen_lt (continuous_apply 1) (continuous_apply 0)).inter
        (isOpen_lt continuous_const (continuous_apply 1))
    have hη0_mem : (![5 / 6, 1 / 6] : Fin 2 → ℝ) ∈ U := by
      dsimp [U]; norm_num
    have hV_eq_on_U : ∀ η ∈ U, V η = V0 η := by
      intro η hη
      have h01 : 0 ≤ η 0 := (hη.2.trans hη.1).le
      have h10 : 0 ≤ η 1 := hη.2.le
      have hmin1 : θ (η 0) (η 1) = η 1 := by
        dsimp [θ]; rw [minPowWeight_one_of_nonneg h01 h10, min_eq_right hη.1.le]
      have hmin2 : θ (η 1) (η 0) = η 1 := by
        dsimp [θ]; rw [minPowWeight_one_of_nonneg h10 h01, min_eq_left hη.1.le]
      have hne0 : G.neighborFinset 0 = {1} := by ext l; fin_cases l <;> decide
      have hne1 : G.neighborFinset 1 = {0} := by ext l; fin_cases l <;> decide
      dsimp [V, V0]
      rw [Fin.sum_univ_two, hne0, hne1, Finset.sum_singleton, Finset.sum_singleton]
      simp only [F, partialDeriv_kuramotoGraphPotential, one_pow, mul_one, hmin1, hmin2]
      ring
    have hV0_fderiv : HasFDerivAt V0
        ((((![5 / 6, 1 / 6] : Fin 2 → ℝ) 0 - (![5 / 6, 1 / 6] : Fin 2 → ℝ) 1) *
          (![5 / 6, 1 / 6] : Fin 2 → ℝ) 1) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) -
             (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) +
          ((1 / 2 : ℝ) * ((![5 / 6, 1 / 6] : Fin 2 → ℝ) 0 - (![5 / 6, 1 / 6] : Fin 2 → ℝ) 1) ^ 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
        ![5 / 6, 1 / 6] := by
      let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
      let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
      have hd01 : HasFDerivAt (fun η : Fin 2 → ℝ ↦ η 0 - η 1) (p0 - p1) ![5 / 6, 1 / 6] :=
        p0.hasFDerivAt.sub p1.hasFDerivAt
      have hsq : HasFDerivAt (fun η : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (η 0 - η 1) ^ 2)
          (((![5 / 6, 1 / 6] : Fin 2 → ℝ) 0 - (![5 / 6, 1 / 6] : Fin 2 → ℝ) 1) • (p0 - p1))
          ![5 / 6, 1 / 6] := by
        refine ((hd01.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
        ext v
        dsimp [p0, p1]
        simp [smul_eq_mul]
        ring
      refine (hsq.mul p1.hasFDerivAt).congr_fderiv ?_
      ext v
      dsimp [p0, p1]
      simp [smul_eq_mul]
      ring
    have hV_fderiv : HasFDerivAt V _ ![5 / 6, 1 / 6] :=
      hV0_fderiv.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU_open.mem_nhds hη0_mem) hV_eq_on_U)
    rw [partialDeriv_def, hV_fderiv.fderiv]
    fin_cases j <;> simp <;> norm_num
  have hderiv_S : ∀ t ≥ 0, ∀ j : Fin 2,
      HasDerivAt (fun s ↦ S s j)
        (-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
            (1 : ℝ) * (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l) +
          partialDeriv (fun η ↦
            (1 / 2 : ℝ) * ∑ k : Fin 2, ∑ l ∈ G.neighborFinset k,
              ((1 : ℝ) / 2) * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l))
            (ρ t) j) t := by
    intro t _ j
    have hS0 : ∀ l : Fin 2, S t j - S t l = 0 := by
      intro l; fin_cases j <;> fin_cases l <;> simp [S]
    have hsum0 : (∑ l ∈ G.neighborFinset j,
        (1 : ℝ) * (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l)) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ by rw [hS0 l]; ring
    rw [hsum0, mul_zero, zero_add]
    change HasDerivAt (fun s ↦ S s j) (partialDeriv _ ![5 / 6, 1 / 6] j) t
    rw [hV_partial j]
    have hs_eq : (fun s : ℝ ↦ S s j) = fun s : ℝ ↦ s / 9 := by
      ext s; fin_cases j <;> simp [S]
    rw [hs_eq]
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const (9 : ℝ)
  have hsol : SolvesDiscreteHamiltonian G (fun _ _ ↦ 1) θ F ρ S :=
    ⟨hderiv_rho, hderiv_S⟩
  have hadj01 : G.Adj 0 1 := by decide
  have hnot_diff : ¬ Tendsto (fun t ↦ ρ t 0 - ρ t 1) atTop (𝓝 0) := by
    intro hlim
    have hconst : Tendsto (fun _ : ℝ ↦ (2 / 3 : ℝ)) atTop (𝓝 0) :=
      hlim.congr (fun t ↦ by norm_num [ρ])
    have h0 : (2 / 3 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    norm_num at h0
  have hnot_min : ¬ Tendsto (fun t ↦ min (ρ t 0) (ρ t 1)) atTop (𝓝 0) := by
    intro hlim
    have hconst : Tendsto (fun _ : ℝ ↦ (1 / 6 : ℝ)) atTop (𝓝 0) :=
      hlim.congr (fun t ↦ by norm_num [ρ])
    have h0 : (1 / 6 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    norm_num at h0
  have hnot_eq : ∀ t, ρ t ∉ graphEquilibriumSet G := by
    intro t hmem
    rw [graphEquilibriumSet_def] at hmem
    rcases hmem.2 0 1 hadj01 with heq | hmin
    · have := heq; norm_num [ρ] at this
    · have := hmin; norm_num [ρ] at this
  exact ⟨hsol, hprob, isMinIncreasingWeight_min, hadj01, hnot_diff, hnot_min, hnot_eq⟩

private lemma partialDeriv_graphPot_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ → ℝ → ℝ}
    (hθsym : ∀ x y, θ x y = θ y x) (hθdiff : Differentiable ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    (κ : ℝ) (η : V → ℝ) (j : V) :
    partialDeriv (fun ζ : V → ℝ ↦
      (1 / 2 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
        ((1 : ℝ) / 2) * (partialDeriv (kuramotoGraphPotential κ 1) ζ k -
          partialDeriv (kuramotoGraphPotential κ 1) ζ l) ^ 2 * θ (ζ k) (ζ l)) η j =
    κ ^ 2 * ∑ l ∈ G.neighborFinset j, (η j - η l) * θ (η j) (η l) +
      (κ ^ 2 / 2) * ∑ l ∈ G.neighborFinset j,
        (η j - η l) ^ 2 * partialTheta1 θ (η j) (η l) := by
  let V_pot : (V → ℝ) → ℝ := fun ζ ↦
    (1 / 2 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
      ((1 : ℝ) / 2) * (partialDeriv (kuramotoGraphPotential κ 1) ζ k -
        partialDeriv (kuramotoGraphPotential κ 1) ζ l) ^ 2 * θ (ζ k) (ζ l)
  have hV_simp : V_pot = fun ζ ↦
      (κ ^ 2 / 4) * ∑ k : V, ∑ l ∈ G.neighborFinset k, (ζ k - ζ l) ^ 2 * θ (ζ k) (ζ l) := by
    ext ζ
    dsimp [V_pot]
    have hinner : ∀ k : V, (∑ l ∈ G.neighborFinset k,
        ((1 : ℝ) / 2) * (partialDeriv (kuramotoGraphPotential κ 1) ζ k -
          partialDeriv (kuramotoGraphPotential κ 1) ζ l) ^ 2 * θ (ζ k) (ζ l)) =
        (κ ^ 2 / 2) * ∑ l ∈ G.neighborFinset k, (ζ k - ζ l) ^ 2 * θ (ζ k) (ζ l) := by
      intro k
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [partialDeriv_kuramotoGraphPotential, one_pow, mul_one]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    ring
  change partialDeriv V_pot η j = _
  rw [hV_simp, partialDeriv_def]
  have hθ_comp : ∀ k l : V, Differentiable ℝ (fun ζ : V → ℝ ↦ θ (ζ k) (ζ l)) := fun k l ↦
    hθdiff.comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) k).differentiable).prodMk
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) l).differentiable))
  have hV_diff : DifferentiableAt ℝ (fun ζ : V → ℝ ↦
      (κ ^ 2 / 4) * ∑ k : V, ∑ l ∈ G.neighborFinset k, (ζ k - ζ l) ^ 2 * θ (ζ k) (ζ l)) η := by
    refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun k _ ↦
      DifferentiableAt.fun_sum fun l _ ↦ ?_) _
    exact (((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) k).differentiableAt).sub
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) l).differentiableAt)).pow 2).mul
        (hθ_comp k l η))
  let dir : ℝ → V → ℝ := fun t ↦ η + t • (Pi.single j (1 : ℝ) : V → ℝ)
  have hdir : HasDerivAt dir (Pi.single j (1 : ℝ)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : V → ℝ)).const_add η).congr_deriv
      (one_smul _ _)
  have hdir0 : dir 0 = η := by simp [dir]
  have hV_diff0 : HasFDerivAt (fun ζ : V → ℝ ↦
      (κ ^ 2 / 4) * ∑ k : V, ∑ l ∈ G.neighborFinset k, (ζ k - ζ l) ^ 2 * θ (ζ k) (ζ l))
      (fderiv ℝ (fun ζ : V → ℝ ↦
        (κ ^ 2 / 4) * ∑ k : V, ∑ l ∈ G.neighborFinset k, (ζ k - ζ l) ^ 2 * θ (ζ k) (ζ l)) η)
      (dir 0) := by
    rw [hdir0]; exact hV_diff.hasFDerivAt
  have hcomp := hV_diff0.comp_hasDerivAt 0 hdir
  have hcoord : ∀ k : V, HasDerivAt (fun t ↦ dir t k) (if k = j then 1 else 0) 0 := by
    intro k
    have hk := (hasDerivAt_pi.mp hdir) k
    refine hk.congr_deriv ?_
    simp [Pi.single_apply, eq_comm]
  have hterm : ∀ k l : V, k ≠ l →
      HasDerivAt (fun t ↦ (dir t k - dir t l) ^ 2 * θ (dir t k) (dir t l))
        ((if k = j then 2 * (η k - η l) * θ (η k) (η l) +
            (η k - η l) ^ 2 * partialTheta1 θ (η k) (η l) else 0) +
          (if l = j then -2 * (η k - η l) * θ (η k) (η l) +
            (η k - η l) ^ 2 * partialTheta2 θ (η k) (η l) else 0)) 0 := by
    intro k l hkl
    have hdiff_kl : HasDerivAt (fun t ↦ dir t k - dir t l)
        ((if k = j then (1 : ℝ) else 0) - (if l = j then (1 : ℝ) else 0)) 0 :=
      (hcoord k).sub (hcoord l)
    have hdir0_coord : ∀ m : V, dir 0 m = η m := fun m ↦ by rw [hdir0]
    have hsq_kl : HasDerivAt (fun t ↦ (dir t k - dir t l) ^ 2)
        (2 * (η k - η l) * ((if k = j then (1 : ℝ) else 0) - if l = j then 1 else 0)) 0 := by
      refine (hdiff_kl.pow 2).congr_deriv ?_
      simp [hdir0_coord]
    have hth_kl := hasDerivAt_theta_comp
      (by rw [hdir0_coord k, hdir0_coord l]; exact hθdiff (η k, η l)) (hcoord k) (hcoord l)
    have hmul := hsq_kl.mul hth_kl
    simp only [hdir0_coord] at hmul
    refine hmul.congr_deriv ?_
    by_cases hkj : k = j <;> by_cases hlj : l = j
    · exact absurd (hkj.trans hlj.symm) hkl
    · simp only [hkj, hlj, ↓reduceIte, sub_zero, mul_one, mul_zero, add_zero]
    · simp only [hkj, hlj, ↓reduceIte, zero_sub, mul_neg, mul_one, mul_zero, zero_add]
      ring
    · simp [hkj, hlj]
  have hsum_deriv : HasDerivAt (fun t ↦
      (κ ^ 2 / 4) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
        (dir t k - dir t l) ^ 2 * θ (dir t k) (dir t l))
      ((κ ^ 2 / 4) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
        ((if k = j then 2 * (η k - η l) * θ (η k) (η l) +
            (η k - η l) ^ 2 * partialTheta1 θ (η k) (η l) else 0) +
          (if l = j then -2 * (η k - η l) * θ (η k) (η l) +
            (η k - η l) ^ 2 * partialTheta2 θ (η k) (η l) else 0))) 0 := by
    refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l hl ↦ ?_).const_mul (κ ^ 2 / 4)
    have hkl : k ≠ l := G.ne_of_adj ((SimpleGraph.mem_neighborFinset G k l).mp hl)
    exact hterm k l hkl
  have hcomp' : HasDerivAt (fun t ↦
      (κ ^ 2 / 4) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
        (dir t k - dir t l) ^ 2 * θ (dir t k) (dir t l))
      (fderiv ℝ (fun ζ : V → ℝ ↦ (κ ^ 2 / 4) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
        (ζ k - ζ l) ^ 2 * θ (ζ k) (ζ l)) η (Pi.single j (1 : ℝ))) 0 :=
    hcomp
  have hfderiv_eq := hcomp'.unique hsum_deriv
  rw [hfderiv_eq]
  have hsum1 : (∑ k : V, ∑ l ∈ G.neighborFinset k,
      if k = j then 2 * (η k - η l) * θ (η k) (η l) +
        (η k - η l) ^ 2 * partialTheta1 θ (η k) (η l) else 0) =
      ∑ l ∈ G.neighborFinset j, (2 * (η j - η l) * θ (η j) (η l) +
        (η j - η l) ^ 2 * partialTheta1 θ (η j) (η l)) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hsum2 : (∑ k : V, ∑ l ∈ G.neighborFinset k,
      if l = j then -2 * (η k - η l) * θ (η k) (η l) +
        (η k - η l) ^ 2 * partialTheta2 θ (η k) (η l) else 0) =
      ∑ k ∈ G.neighborFinset j, (2 * (η j - η k) * θ (η j) (η k) +
        (η j - η k) ^ 2 * partialTheta1 θ (η j) (η k)) := by
    rw [sum_neighbor_swap_fg G, Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hθsym (η k) (η j), partialTheta2_eq_partialTheta1_swap hθsym (η k) (η j)]
      ring
    · intro l _ hlj; simp [hlj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hsplit : (∑ k : V, ∑ l ∈ G.neighborFinset k,
      ((if k = j then 2 * (η k - η l) * θ (η k) (η l) +
          (η k - η l) ^ 2 * partialTheta1 θ (η k) (η l) else 0) +
       (if l = j then -2 * (η k - η l) * θ (η k) (η l) +
          (η k - η l) ^ 2 * partialTheta2 θ (η k) (η l) else 0))) =
      (∑ k : V, ∑ l ∈ G.neighborFinset k,
        if k = j then 2 * (η k - η l) * θ (η k) (η l) +
          (η k - η l) ^ 2 * partialTheta1 θ (η k) (η l) else 0) +
      (∑ k : V, ∑ l ∈ G.neighborFinset k,
        if l = j then -2 * (η k - η l) * θ (η k) (η l) +
          (η k - η l) ^ 2 * partialTheta2 θ (η k) (η l) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_add_distrib
  rw [hsplit, hsum1, hsum2, ← two_mul, Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

/-- Repaired gradient-flow reduction for Proposition : if `θ` is `C¹` and symmetric,
`(ρ, S)` solves `SolvesDiscreteHamiltonian G (fun _ _ ↦ 1) θ (kuramotoGraphPotential κ 1) ρ S`,
and `S_j(0) = -∂_j ℱ(ρ(0)) = κ ρ_j(0)`, then `S_j(t) = κ ρ_j(t)` for all `t ≥ 0`. If moreover
`∀ t ≥ 0, IsProbDist (ρ t)`, then `ρ` solves `SolvesGraphFirstOrder G κ θ ρ`. -/
theorem prop3_2_repaired_reduction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℝ} {θ : ℝ → ℝ → ℝ} {ρ S : ℝ → V → ℝ}
    (hθsym : ∀ x y, θ x y = θ y x)
    (hθc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    (hsol : SolvesDiscreteHamiltonian G (fun _ _ ↦ 1) θ (kuramotoGraphPotential κ 1) ρ S)
    (hinit : ∀ j : V, S 0 j = -partialDeriv (kuramotoGraphPotential κ 1) (ρ 0) j) :
    (∀ t ≥ 0, ∀ j : V, S t j = κ * ρ t j) ∧
      ((∀ t ≥ 0, IsProbDist (ρ t)) → SolvesGraphFirstOrder G κ θ ρ) := by
  have hθdiff : Differentiable ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2) :=
    hθc1.differentiable one_ne_zero
  have hθ_cont : Continuous (fun p : ℝ × ℝ ↦ θ p.1 p.2) := hθc1.continuous
  have hθ1_cont : Continuous (fun p : ℝ × ℝ ↦ partialTheta1 θ p.1 p.2) := by
    have hf : Continuous (fderiv ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2)) :=
      hθc1.continuous_fderiv one_ne_zero
    have heq : (fun p : ℝ × ℝ ↦ partialTheta1 θ p.1 p.2) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ θ q.1 q.2) p (1, 0) := by
      ext p
      rw [partialTheta1_def]
      have hp : HasDerivAt (fun u ↦ (u, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hcomp := (hθdiff (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.1 hp
      exact hcomp.deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hf
  let ξ : ℝ → V → ℝ := fun t j ↦ S t j - κ * ρ t j
  have hξ_init : ∀ j : V, ξ 0 j = 0 := by
    intro j
    have h0 := hinit j
    simp only [partialDeriv_kuramotoGraphPotential, one_pow, mul_one, neg_mul, neg_neg] at h0
    simp [ξ, h0]
  have hξ_deriv : ∀ t ≥ 0, ∀ j : V, HasDerivAt (fun s ↦ ξ s j)
      (-(∑ l ∈ G.neighborFinset j,
          (κ * θ (ρ t j) (ρ t l) +
            (1 / 2 : ℝ) * ((S t j - S t l) + κ * (ρ t j - ρ t l)) *
              partialTheta1 θ (ρ t j) (ρ t l)) * (ξ t j - ξ t l))) t := by
    intro t ht j
    have hderiv := (hsol.deriv_S t ht j).sub ((hsol.deriv_rho t ht j).const_mul κ)
    refine hderiv.congr_deriv ?_
    have hpot := partialDeriv_graphPot_sum G hθsym hθdiff κ (ρ t) j
    rw [hpot]
    simp only [one_mul]
    have hcomb : (-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
          (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l) +
          (κ ^ 2 * ∑ l ∈ G.neighborFinset j, (ρ t j - ρ t l) * θ (ρ t j) (ρ t l) +
            (κ ^ 2 / 2) * ∑ l ∈ G.neighborFinset j,
              (ρ t j - ρ t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l))) -
        κ * ∑ l ∈ G.neighborFinset j, (S t j - S t l) * θ (ρ t j) (ρ t l) =
        -(∑ l ∈ G.neighborFinset j,
          (κ * θ (ρ t j) (ρ t l) +
            (1 / 2 : ℝ) * ((S t j - S t l) + κ * (ρ t j - ρ t l)) *
              partialTheta1 θ (ρ t j) (ρ t l)) * (ξ t j - ξ t l)) := by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp [ξ]
      ring
    exact hcomb
  have hξ_eq : ∀ t ≥ 0, ∀ j : V, S t j = κ * ρ t j := by
    intro T hT j
    have hρ_cont : ContinuousOn ρ (Icc 0 T) := fun t ht ↦
      (continuousAt_pi.mpr fun i ↦ (hsol.deriv_rho t ht.1 i).continuousAt).continuousWithinAt
    have hS_cont : ContinuousOn S (Icc 0 T) := fun t ht ↦
      (continuousAt_pi.mpr fun i ↦ (hsol.deriv_S t ht.1 i).continuousAt).continuousWithinAt
    let coef : ℝ → V → V → ℝ := fun t i l ↦
      κ * θ (ρ t i) (ρ t l) +
        (1 / 2 : ℝ) * ((S t i - S t l) + κ * (ρ t i - ρ t l)) * partialTheta1 θ (ρ t i) (ρ t l)
    have hcoef_cont : ∀ i l : V, ContinuousOn (fun t ↦ |coef t i l|) (Icc 0 T) := by
      intro i l
      have hρi : ContinuousOn (fun t ↦ ρ t i) (Icc 0 T) :=
        (continuous_apply i).continuousOn.comp hρ_cont (mapsTo_univ _ _)
      have hρl : ContinuousOn (fun t ↦ ρ t l) (Icc 0 T) :=
        (continuous_apply l).continuousOn.comp hρ_cont (mapsTo_univ _ _)
      have hSi : ContinuousOn (fun t ↦ S t i) (Icc 0 T) :=
        (continuous_apply i).continuousOn.comp hS_cont (mapsTo_univ _ _)
      have hSl : ContinuousOn (fun t ↦ S t l) (Icc 0 T) :=
        (continuous_apply l).continuousOn.comp hS_cont (mapsTo_univ _ _)
      have hθ_c : ContinuousOn (fun t ↦ θ (ρ t i) (ρ t l)) (Icc 0 T) :=
        hθ_cont.continuousOn.comp (hρi.prodMk hρl) (mapsTo_univ _ _)
      have hθ1_c : ContinuousOn (fun t ↦ partialTheta1 θ (ρ t i) (ρ t l)) (Icc 0 T) :=
        hθ1_cont.continuousOn.comp (hρi.prodMk hρl) (mapsTo_univ _ _)
      exact ((continuousOn_const.mul hθ_c).add
        ((continuousOn_const.mul ((hSi.sub hSl).add
          (continuousOn_const.mul (hρi.sub hρl)))).mul hθ1_c)).abs
    have hbound_il : ∀ i l : V, ∃ M_il : ℝ, 0 ≤ M_il ∧ ∀ t ∈ Icc 0 T, |coef t i l| ≤ M_il := by
      intro i l
      obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ (hcoef_cont i l)
      exact ⟨|coef t_max i l|, abs_nonneg _, fun t ht ↦ ht_max ht⟩
    choose M_il hM_nn hM_le using hbound_il
    let M : ℝ := ∑ i : V, ∑ l : V, M_il i l
    have hM_nn' : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦ hM_nn i l
    let C : ℝ := 2 * (Fintype.card V : ℝ) * M
    have hξ_pi_deriv : ∀ t ∈ Ico 0 T,
        HasDerivWithinAt ξ (fun i ↦ -(∑ l ∈ G.neighborFinset i, coef t i l * (ξ t i - ξ t l)))
          (Ici t) t := by
      intro t ht
      exact (hasDerivAt_pi.mpr (fun i ↦ hξ_deriv t ht.1 i)).hasDerivWithinAt
    have hξ_cont : ContinuousOn ξ (Icc 0 T) :=
      fun t ht ↦ (continuousAt_pi.mpr fun i ↦
        ((hsol.deriv_S t ht.1 i).sub ((hsol.deriv_rho t ht.1 i).const_mul κ)).continuousAt)
        |>.continuousWithinAt
    have hnorm_bd : ∀ t ∈ Ico 0 T,
        ‖(fun i ↦ -(∑ l ∈ G.neighborFinset i, coef t i l * (ξ t i - ξ t l)))‖ ≤ C * ‖ξ t‖ := by
      intro t ht
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
      intro i
      rw [Real.norm_eq_abs, abs_neg]
      calc |∑ l ∈ G.neighborFinset i, coef t i l * (ξ t i - ξ t l)|
          ≤ ∑ l ∈ G.neighborFinset i, |coef t i l * (ξ t i - ξ t l)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l ∈ G.neighborFinset i, M * (2 * ‖ξ t‖) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul]
            have hcoef_bd : |coef t i l| ≤ M := by
              calc |coef t i l| ≤ M_il i l := hM_le i l t (Ico_subset_Icc_self ht)
                _ ≤ ∑ l' : V, M_il i l' :=
                    Finset.single_le_sum (fun l' _ ↦ hM_nn i l') (Finset.mem_univ l)
                _ ≤ M := Finset.single_le_sum (fun i' _ ↦
                    Finset.sum_nonneg fun l' _ ↦ hM_nn i' l') (Finset.mem_univ i)
            have hξ_diff : |ξ t i - ξ t l| ≤ 2 * ‖ξ t‖ := by
              have hi_le : |ξ t i| ≤ ‖ξ t‖ := norm_le_pi_norm (ξ t) i
              have hl_le : |ξ t l| ≤ ‖ξ t‖ := norm_le_pi_norm (ξ t) l
              calc |ξ t i - ξ t l| ≤ |ξ t i| + |ξ t l| := abs_sub _ _
                _ ≤ ‖ξ t‖ + ‖ξ t‖ := add_le_add hi_le hl_le
                _ = 2 * ‖ξ t‖ := by ring
            exact mul_le_mul hcoef_bd hξ_diff (abs_nonneg _) hM_nn'
        _ ≤ (Fintype.card V : ℝ) * (M * (2 * ‖ξ t‖)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (G.neighborFinset i).card_le_univ)
              (mul_nonneg hM_nn' (mul_nonneg zero_le_two (norm_nonneg _)))
        _ = C * ‖ξ t‖ := by dsimp [C]; ring
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := C) (a := 0) (b := T)
      hξ_cont hξ_pi_deriv (funext hξ_init) hnorm_bd T ⟨hT, le_rfl⟩
    exact sub_eq_zero.mp (congr_fun hzero j)
  refine ⟨hξ_eq, fun hprob ↦ ⟨hprob, fun t ht j ↦ ?_⟩⟩
  have hderiv := hsol.deriv_rho t ht j
  refine hderiv.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [one_mul, hξ_eq t ht j, hξ_eq t ht l]
  ring

/-- Repaired Proposition : under `C¹` symmetry, `IsEdgeWeight θ`, `0 < κ`,
probability invariance `IsProbDist (ρ t)`, and initial gradient-flow reduction
`S 0 j = -partialDeriv (kuramotoGraphPotential κ 1) (ρ 0) j`, any solution of
`SolvesDiscreteHamiltonian G (fun _ _ ↦ 1) θ (kuramotoGraphPotential κ 1) ρ S` satisfies the
first-order Barbalat equilibrium convergence and `\eqref{F-14}` when `ρ` converges. -/
theorem prop3_2_repaired {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℝ} (hκ : 0 < κ) {θ : ℝ → ℝ → ℝ}
    (hθ : IsEdgeWeight θ) (hθc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2))
    {ρ S : ℝ → V → ℝ}
    (hsol : SolvesDiscreteHamiltonian G (fun _ _ ↦ 1) θ (kuramotoGraphPotential κ 1) ρ S)
    (hprob : ∀ t ≥ 0, IsProbDist (ρ t))
    (hinit : ∀ j : V, S 0 j = -partialDeriv (kuramotoGraphPotential κ 1) (ρ 0) j) :
    (∀ j l : V, G.Adj j l →
      Tendsto (fun t ↦ min |ρ t j - ρ t l| (min (ρ t j) (ρ t l))) atTop (𝓝 0)) ∧
      (∀ {ρ_inf : V → ℝ}, Tendsto ρ atTop (𝓝 ρ_inf) →
        ρ_inf ∈ graphEquilibriumSet G ∧
          ∀ j l : V, G.Adj j l →
            Tendsto (fun t ↦ ρ t j - ρ t l) atTop (𝓝 0) ∨
              Tendsto (fun t ↦ min (ρ t j) (ρ t l)) atTop (𝓝 0)) := by
  have h1 := (prop3_2_repaired_reduction G hθ.symm hθc1 hsol hinit).2 hprob
  exact ⟨fun j l hadj ↦ tendsto_min_abs_sub_min_zero_graphFirstOrder G hκ hθ h1 hadj,
    fun hlim ↦ (limit_mem_graphEquilibriumSet G hκ hθ h1).2 hlim⟩

end Proposition32

section GlobalExistenceAndNonvacuity

private noncomputable def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)

private lemma clamp01_mem_Icc (u : ℝ) : clamp01 u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩

private lemma clamp01_eq_of_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : clamp01 u = u := by
  rw [clamp01, min_eq_right hu.2, max_eq_right hu.1]

private lemma clamp01_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : clamp01 u = 0 := by
  rw [clamp01, min_eq_right (hu.trans zero_le_one), max_eq_left hu]

private lemma abs_clamp01_sub_le (x y : ℝ) : |clamp01 x - clamp01 y| ≤ |x - y| := by
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    have h0 := abs_nonneg (a - b)
    have h1 := le_abs_self (a - b)
    have h2 := neg_le_abs (a - b)
    rw [abs_sub_le_iff]
    constructor
    · rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
        simp only [min_eq_left, min_eq_right, *] <;> linarith
    · rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
        simp only [min_eq_left, min_eq_right, *] <;> linarith
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    have h0 := abs_nonneg (a - b)
    have h1 := le_abs_self (a - b)
    have h2 := neg_le_abs (a - b)
    rw [abs_sub_le_iff]
    constructor
    · rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
        simp only [max_eq_left, max_eq_right, *] <;> linarith
    · rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
        simp only [max_eq_left, max_eq_right, *] <;> linarith
  exact (hmax (min 1 x) (min 1 y)).trans (hmin x y)

/-- Global-in-time existence on the probability simplex for the first-order graph Kuramoto ODE
`\eqref{F-12}` when `θ` is symmetric and Lipschitz on `[0, 1]²` and vanishes on `{0} × [0, 1]`. -/
theorem exists_solvesGraphFirstOrder_of_lipschitzOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℝ) {θ : ℝ → ℝ → ℝ} {K : NNReal}
    (hθsym : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, θ x y = θ y x)
    (hθlip : LipschitzOnWith K (fun p : ℝ × ℝ ↦ θ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hθzero : ∀ y ∈ Icc (0 : ℝ) 1, θ 0 y = 0) {ρ₀ : V → ℝ} (hρ₀ : IsProbDist ρ₀) :
    ∃ ρ : ℝ → V → ℝ, SolvesGraphFirstOrder G κ θ ρ ∧ ρ 0 = ρ₀ := by
  let M : ℝ := |θ 0 0| + (K : ℝ)
  have hM : 0 ≤ M := by positivity
  have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hθ_bd : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |θ a b| ≤ M := by
    intro a ha b hb
    have hdist := hθlip.dist_le_mul (a, b) ⟨ha, hb⟩ (0, 0) h00_mem
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero] at hdist
    have ha1 : |a| ≤ 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
    have hb1 : |b| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
    calc |θ a b| ≤ |θ a b - θ 0 0| + |θ 0 0| := by
          simpa only [sub_add_cancel] using abs_add_le (θ a b - θ 0 0) (θ 0 0)
      _ ≤ (K : ℝ) * max |a| |b| + |θ 0 0| := add_le_add hdist le_rfl
      _ ≤ (K : ℝ) * 1 + |θ 0 0| :=
          add_le_add (mul_le_mul_of_nonneg_left (max_le ha1 hb1) K.coe_nonneg) le_rfl
      _ = M := by dsimp [M]; ring
  let v : (V → ℝ) → (V → ℝ) := fun η j ↦
    κ * ∑ l ∈ G.neighborFinset j, θ (clamp01 (η j)) (clamp01 (η l)) *
      (clamp01 (η j) - clamp01 (η l))
  let C_lip : NNReal := ⟨|κ| * (Fintype.card V : ℝ) * ((K : ℝ) + 2 * M), by positivity⟩
  have hv_lip : LipschitzWith C_lip v := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro η₁ η₂
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg C_lip.coe_nonneg dist_nonneg)]
    intro j
    rw [Real.norm_eq_abs, Pi.sub_apply]
    have hterm_lip : ∀ l : V,
        |θ (clamp01 (η₁ j)) (clamp01 (η₁ l)) * (clamp01 (η₁ j) - clamp01 (η₁ l)) -
          θ (clamp01 (η₂ j)) (clamp01 (η₂ l)) * (clamp01 (η₂ j) - clamp01 (η₂ l))| ≤
          ((K : ℝ) + 2 * M) * dist η₁ η₂ := fun l ↦ by
      let a₁ := clamp01 (η₁ j); let b₁ := clamp01 (η₁ l)
      let a₂ := clamp01 (η₂ j); let b₂ := clamp01 (η₂ l)
      have ha₁ := clamp01_mem_Icc (η₁ j); have hb₁ := clamp01_mem_Icc (η₁ l)
      have ha₂ := clamp01_mem_Icc (η₂ j); have hb₂ := clamp01_mem_Icc (η₂ l)
      have hdist_j : |η₁ j - η₂ j| ≤ dist η₁ η₂ := by
        simpa only [dist_eq_norm, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (η₁ - η₂) j
      have hdist_l : |η₁ l - η₂ l| ≤ dist η₁ η₂ := by
        simpa only [dist_eq_norm, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (η₁ - η₂) l
      have hθ_sub : |θ a₁ b₁ - θ a₂ b₂| ≤ (K : ℝ) * dist η₁ η₂ := by
        have h1 := hθlip.dist_le_mul (a₁, b₁) ⟨ha₁, hb₁⟩ (a₂, b₂) ⟨ha₂, hb₂⟩
        simp only [Prod.dist_eq, Real.dist_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (max_le ((abs_clamp01_sub_le _ _).trans hdist_j)
            ((abs_clamp01_sub_le _ _).trans hdist_l)) K.coe_nonneg)
      have hdiff1 : |a₁ - b₁| ≤ 1 := abs_le.mpr ⟨by linarith [ha₁.1, hb₁.2],
        by linarith [ha₁.2, hb₁.1]⟩
      have hdiff_sub : |(a₁ - b₁) - (a₂ - b₂)| ≤ 2 * dist η₁ η₂ := by
        calc |(a₁ - b₁) - (a₂ - b₂)| = |(a₁ - a₂) - (b₁ - b₂)| := by ring_nf
          _ ≤ |a₁ - a₂| + |b₁ - b₂| := abs_sub _ _
          _ ≤ |η₁ j - η₂ j| + |η₁ l - η₂ l| :=
              add_le_add (abs_clamp01_sub_le _ _) (abs_clamp01_sub_le _ _)
          _ ≤ dist η₁ η₂ + dist η₁ η₂ := add_le_add hdist_j hdist_l
          _ = 2 * dist η₁ η₂ := by ring
      have hsplit : θ a₁ b₁ * (a₁ - b₁) - θ a₂ b₂ * (a₂ - b₂) =
          (θ a₁ b₁ - θ a₂ b₂) * (a₁ - b₁) + θ a₂ b₂ * ((a₁ - b₁) - (a₂ - b₂)) := by ring
      calc |θ a₁ b₁ * (a₁ - b₁) - θ a₂ b₂ * (a₂ - b₂)|
          ≤ |(θ a₁ b₁ - θ a₂ b₂) * (a₁ - b₁)| + |θ a₂ b₂ * ((a₁ - b₁) - (a₂ - b₂))| := by
            rw [hsplit]; exact abs_add_le _ _
        _ = |θ a₁ b₁ - θ a₂ b₂| * |a₁ - b₁| + |θ a₂ b₂| * |(a₁ - b₁) - (a₂ - b₂)| := by
            rw [abs_mul, abs_mul]
        _ ≤ (K : ℝ) * dist η₁ η₂ * 1 + M * (2 * dist η₁ η₂) :=
            add_le_add (mul_le_mul hθ_sub hdiff1 (abs_nonneg _) (by positivity))
              (mul_le_mul (hθ_bd a₂ ha₂ b₂ hb₂) hdiff_sub (abs_nonneg _) hM)
        _ = ((K : ℝ) + 2 * M) * dist η₁ η₂ := by ring
    dsimp [v]
    rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
    calc |κ| * |∑ l ∈ G.neighborFinset j,
            (θ (clamp01 (η₁ j)) (clamp01 (η₁ l)) * (clamp01 (η₁ j) - clamp01 (η₁ l)) -
             θ (clamp01 (η₂ j)) (clamp01 (η₂ l)) * (clamp01 (η₂ j) - clamp01 (η₂ l)))|
        ≤ |κ| * ∑ l ∈ G.neighborFinset j,
            |θ (clamp01 (η₁ j)) (clamp01 (η₁ l)) * (clamp01 (η₁ j) - clamp01 (η₁ l)) -
             θ (clamp01 (η₂ j)) (clamp01 (η₂ l)) * (clamp01 (η₂ j) - clamp01 (η₂ l))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ |κ| * ∑ _l ∈ G.neighborFinset j, (((K : ℝ) + 2 * M) * dist η₁ η₂) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hterm_lip l) (abs_nonneg _)
      _ ≤ |κ| * ((Fintype.card V : ℝ) * (((K : ℝ) + 2 * M) * dist η₁ η₂)) := by
          gcongr
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (G.neighborFinset j).card_le_univ) (by positivity)
      _ = (C_lip : ℝ) * dist η₁ η₂ := by
          rw [show (C_lip : ℝ) = |κ| * (Fintype.card V : ℝ) * ((K : ℝ) + 2 * M) from rfl]; ring
  let ρ : ℝ → V → ℝ := ODE.globalSolution v hv_lip ρ₀
  have hρ0 : ρ 0 = ρ₀ := ODE.globalSolution_zero v hv_lip ρ₀
  have hρ_deriv : ∀ t : ℝ, HasDerivAt ρ (v (ρ t)) t := ODE.hasDerivAt_globalSolution v hv_lip ρ₀
  have hsum_v : ∀ η : V → ℝ, ∑ j : V, v η j = 0 := fun η ↦ by
    dsimp [v]
    rw [← Finset.mul_sum]
    have hskew : (∑ j : V, ∑ l ∈ G.neighborFinset j,
        θ (clamp01 (η j)) (clamp01 (η l)) * (clamp01 (η j) - clamp01 (η l))) =
        -∑ j : V, ∑ l ∈ G.neighborFinset j,
          θ (clamp01 (η j)) (clamp01 (η l)) * (clamp01 (η j) - clamp01 (η l)) := by
      conv_lhs => rw [sum_neighbor_swap_fg G]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [hθsym _ (clamp01_mem_Icc _) _ (clamp01_mem_Icc _)]; ring
    rw [show (∑ j : V, ∑ l ∈ G.neighborFinset j,
      θ (clamp01 (η j)) (clamp01 (η l)) * (clamp01 (η j) - clamp01 (η l))) = 0 by linarith,
      mul_zero]
  have hsum_one : ∀ t : ℝ, ∑ j : V, ρ t j = 1 := fun t ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ ∑ j : V, ρ u j) 0 s := fun s ↦
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hasDerivAt_pi.mp (hρ_deriv s)) j).congr_deriv (hsum_v (ρ s))
    have hconst : (∑ j : V, ρ t j) = ∑ j : V, ρ 0 j := by
      rcases le_total 0 t with ht | ht
      · rcases ht.eq_or_lt with rfl | hpos
        · rfl
        · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun u ↦ ∑ j : V, ρ u j)
            (fun _ ↦ (0 : ℝ)) hpos (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
            (fun s _ ↦ hd s)
          rcases div_eq_zero_iff.mp hc.symm with hsub | h0
          · exact sub_eq_zero.mp hsub
          · exact absurd h0 (sub_ne_zero.mpr hpos.ne')
      · rcases ht.eq_or_lt with rfl | hneg
        · rfl
        · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun u ↦ ∑ j : V, ρ u j)
            (fun _ ↦ (0 : ℝ)) hneg (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
            (fun s _ ↦ hd s)
          rcases div_eq_zero_iff.mp hc.symm with hsub | h0
          · exact (sub_eq_zero.mp hsub).symm
          · exact absurd h0 (sub_ne_zero.mpr hneg.ne')
    rw [hconst, hρ0, hρ₀.sum_eq_one]
  have hnonneg : ∀ t ≥ 0, ∀ j : V, 0 ≤ ρ t j := fun t ht j ↦ by
    have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun s ↦ -ρ s j) (y' := fun s ↦ -v (ρ s) j) (B := 0)
      (fun s _ ↦ ((hasDerivAt_pi.mp (hρ_deriv s)) j).neg.continuousAt.continuousWithinAt)
      (fun s _ ↦ ((hasDerivAt_pi.mp (hρ_deriv s)) j).neg.hasDerivWithinAt)
      (by simp only [hρ0]; linarith [hρ₀.nonneg j])
      (fun s _ hgt ↦ by
        have hlt0 : ρ s j ≤ 0 := by linarith
        have hclamp0 : clamp01 (ρ s j) = 0 := clamp01_eq_zero_of_nonpos hlt0
        have hv0 : v (ρ s) j = 0 := by
          dsimp [v]; rw [hclamp0]
          exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ by
            rw [hθzero _ (clamp01_mem_Icc _), zero_mul])
        rw [hv0, neg_zero])
      t ht
    linarith
  have hprob : ∀ t ≥ 0, IsProbDist (ρ t) := fun t ht ↦
    isProbDist_iff.mpr ⟨hnonneg t ht, hsum_one t⟩
  refine ⟨ρ, ⟨hprob, fun t ht j ↦ ?_⟩, hρ0⟩
  have hpt := (hasDerivAt_pi.mp (hρ_deriv t)) j
  refine hpt.congr_deriv ?_
  dsimp [v]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [clamp01_eq_of_mem ((hprob t ht).mem_Icc j), clamp01_eq_of_mem ((hprob t ht).mem_Icc l)]

/-- Global-in-time existence on the probability simplex for `SolvesGraphFirstOrder G κ θ ρ`
under `IsEdgeWeight θ`. -/
theorem exists_solvesGraphFirstOrder {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℝ) {θ : ℝ → ℝ → ℝ}
    (hθ : IsEdgeWeight θ) {ρ₀ : V → ℝ} (hρ₀ : IsProbDist ρ₀) :
    ∃ ρ : ℝ → V → ℝ, SolvesGraphFirstOrder G κ θ ρ ∧ ρ 0 = ρ₀ :=
  let ⟨_K, hK⟩ := hθ.lipschitz
  exists_solvesGraphFirstOrder_of_lipschitzOn G κ (fun x _ y _ ↦ hθ.symm x y)
    hK (fun y hy ↦ (hθ.eq_zero_iff 0 y le_rfl hy.1).mpr (Or.inl rfl)) hρ₀

/-- Global-in-time existence on the probability simplex for `SolvesCompleteFirstOrder κ θ ρ`
when `θ` is symmetric and Lipschitz on `[0, 1]²` and vanishes on `{0} × [0, 1]`. -/
theorem exists_solvesCompleteFirstOrder_of_lipschitzOn {V : Type*} [Fintype V]
    (κ : ℝ) {θ : ℝ → ℝ → ℝ} {K : NNReal}
    (hθsym : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, θ x y = θ y x)
    (hθlip : LipschitzOnWith K (fun p : ℝ × ℝ ↦ θ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hθzero : ∀ y ∈ Icc (0 : ℝ) 1, θ 0 y = 0) {ρ₀ : V → ℝ} (hρ₀ : IsProbDist ρ₀) :
    ∃ ρ : ℝ → V → ℝ, SolvesCompleteFirstOrder κ θ ρ ∧ ρ 0 = ρ₀ := by
  classical
  obtain ⟨ρ, hsol, h0⟩ := exists_solvesGraphFirstOrder_of_lipschitzOn
    (⊤ : SimpleGraph V) κ hθsym hθlip hθzero hρ₀
  exact ⟨ρ, solvesGraphFirstOrder_top_iff.mp hsol, h0⟩

/-- Global-in-time existence on the probability simplex for `SolvesCompleteFirstOrder κ θ ρ`
under `IsEdgeWeight θ`. -/
theorem exists_solvesCompleteFirstOrder {V : Type*} [Fintype V]
    (κ : ℝ) {θ : ℝ → ℝ → ℝ} (hθ : IsEdgeWeight θ) {ρ₀ : V → ℝ} (hρ₀ : IsProbDist ρ₀) :
    ∃ ρ : ℝ → V → ℝ, SolvesCompleteFirstOrder κ θ ρ ∧ ρ 0 = ρ₀ := by
  classical
  obtain ⟨ρ, hsol, h0⟩ := exists_solvesGraphFirstOrder (⊤ : SimpleGraph V) κ hθ hρ₀
  exact ⟨ρ, solvesGraphFirstOrder_top_iff.mp hsol, h0⟩

/-- Embedding of first-order graph solutions into the second-order discrete Hamiltonian system
via the gradient-flow momentum `S_j(t) = κ ρ_j(t) = -∂_j ℱ(ρ(t))`. -/
theorem discreteHamiltonian_of_graphFirstOrder {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℝ} {θ : ℝ → ℝ → ℝ}
    (hθsym : ∀ x y, θ x y = θ y x)
    (hθc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2)) {ρ : ℝ → V → ℝ}
    (hsol : SolvesGraphFirstOrder G κ θ ρ) :
    SolvesDiscreteHamiltonian G (fun _ _ ↦ 1) θ (kuramotoGraphPotential κ 1) ρ
      (fun t j ↦ κ * ρ t j) ∧
      ∀ j : V, κ * ρ 0 j = -partialDeriv (kuramotoGraphPotential κ 1) (ρ 0) j := by
  have hθdiff : Differentiable ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2) :=
    hθc1.differentiable one_ne_zero
  refine ⟨⟨fun t ht j ↦ ?_, fun t ht j ↦ ?_⟩, fun j ↦ by
    simp [partialDeriv_kuramotoGraphPotential]⟩
  · refine (hsol.deriv t ht j).congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  · refine ((hsol.deriv t ht j).const_mul κ).congr_deriv ?_
    rw [partialDeriv_graphPot_sum G hθsym hθdiff κ (ρ t) j]
    simp only [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma isEdgeWeight_smoothUnitWeight :
    IsEdgeWeight (fun x y : ℝ ↦ (x ^ 2 / (1 + x ^ 2)) * (y ^ 2 / (1 + y ^ 2))) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / (1 + x ^ 2)
  have hf_pos_den : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  have hf_diff : ∀ x : ℝ, HasDerivAt f (2 * x / (1 + x ^ 2) ^ 2) x := fun x ↦ by
    have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    have hden : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).fun_pow 2)
    refine (hnum.div hden (hf_pos_den x).ne').congr_deriv ?_
    have hne : 1 + x ^ 2 ≠ 0 := (hf_pos_den x).ne'
    field_simp [hne]; ring
  have hf_bd : ∀ x : ℝ, |f x| ≤ 1 := fun x ↦ by
    have hden : 0 < 1 + x ^ 2 := hf_pos_den x
    rw [abs_of_nonneg (div_nonneg (sq_nonneg x) hden.le), div_le_one hden]
    linarith
  have hf_lip : ∀ x y : ℝ, |f x - f y| ≤ |x - y| := fun x y ↦ by
    have hbd : ∀ c : ℝ, ‖2 * c / (1 + c ^ 2) ^ 2‖ ≤ 1 := fun c ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hf_pos_den c) 2),
        div_le_one (pow_pos (hf_pos_den c) 2)]
      have h1 : |2 * c| ≤ 1 + c ^ 2 :=
        abs_le.mpr ⟨by linarith [sq_nonneg (c + 1)], by linarith [sq_nonneg (c - 1)]⟩
      have h2 : 1 + c ^ 2 ≤ (1 + c ^ 2) ^ 2 := by nlinarith [sq_nonneg c]
      exact h1.trans h2
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := fun c ↦ 2 * c / (1 + c ^ 2) ^ 2)
      (fun c _ ↦ (hf_diff c).hasDerivWithinAt) (fun c _ ↦ hbd c) trivial trivial (x := y) (y := x)
    simpa only [one_mul, Real.norm_eq_abs] using hmv
  refine ⟨fun x y ↦ by ring, ⟨2, ?_⟩,
    fun x y _ _ ↦ mul_nonneg (div_nonneg (sq_nonneg x) (hf_pos_den x).le)
      (div_nonneg (sq_nonneg y) (hf_pos_den y).le),
    fun x y _ _ ↦ ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro p _ q _
    simp only [Prod.dist_eq, Real.dist_eq]
    have hsplit : f p.1 * f p.2 - f q.1 * f q.2 =
        (f p.1 - f q.1) * f p.2 + f q.1 * (f p.2 - f q.2) := by ring
    calc |f p.1 * f p.2 - f q.1 * f q.2|
        ≤ |(f p.1 - f q.1) * f p.2| + |f q.1 * (f p.2 - f q.2)| := by
          rw [hsplit]; exact abs_add_le _ _
      _ = |f p.1 - f q.1| * |f p.2| + |f q.1| * |f p.2 - f q.2| := by rw [abs_mul, abs_mul]
      _ ≤ |p.1 - q.1| * 1 + 1 * |p.2 - q.2| :=
          add_le_add (mul_le_mul (hf_lip p.1 q.1) (hf_bd p.2) (abs_nonneg _) (abs_nonneg _))
            (mul_le_mul (hf_bd q.1) (hf_lip p.2 q.2) (abs_nonneg _) zero_le_one)
      _ ≤ max |p.1 - q.1| |p.2 - q.2| + max |p.1 - q.1| |p.2 - q.2| :=
          add_le_add (by simpa only [mul_one] using le_max_left |p.1 - q.1| |p.2 - q.2|)
            (by simpa only [one_mul] using le_max_right |p.1 - q.1| |p.2 - q.2|)
      _ = ((2 : NNReal) : ℝ) * max |p.1 - q.1| |p.2 - q.2| := by norm_num; ring
  · have hf_zero : ∀ z : ℝ, f z = 0 ↔ z = 0 := fun z ↦ by
      dsimp [f]; rw [div_eq_zero_iff, sq_eq_zero_iff]
      exact ⟨fun h ↦ h.elim id fun h1 ↦ absurd h1 (hf_pos_den z).ne', fun hz ↦ Or.inl hz⟩
    change f x * f y = 0 ↔ x = 0 ∨ y = 0
    rw [mul_eq_zero, hf_zero x, hf_zero y]

/-- Non-vacuity witness for `prop3_2_repaired`: on `K₂` with `κ = 1` and the smooth symmetric
weight `θ(x, y) = (x²/(1+x²))(y²/(1+y²))`, starting from `ρ(0) = (3/4, 1/4) ∉ ℰ(K₂)` yields
a global solution `(ρ, S)` satisfying all hypotheses and conclusions of `prop3_2_repaired`. -/
theorem prop3_2_repaired_nonvacuity :
    let G : SimpleGraph (Fin 2) := ⊤
    let θ : ℝ → ℝ → ℝ := fun x y ↦ (x ^ 2 / (1 + x ^ 2)) * (y ^ 2 / (1 + y ^ 2))
    ∃ ρ S : ℝ → Fin 2 → ℝ,
      IsEdgeWeight θ ∧ ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2) ∧
      ρ 0 = ![3 / 4, 1 / 4] ∧ ρ 0 ∉ graphEquilibriumSet G ∧
      SolvesDiscreteHamiltonian G (fun _ _ ↦ 1) θ (kuramotoGraphPotential 1 1) ρ S ∧
      (∀ t ≥ 0, IsProbDist (ρ t)) ∧
      (∀ j : Fin 2, S 0 j = -partialDeriv (kuramotoGraphPotential 1 1) (ρ 0) j) ∧
      (∀ j l : Fin 2, G.Adj j l →
        Tendsto (fun t ↦ min |ρ t j - ρ t l| (min (ρ t j) (ρ t l))) atTop (𝓝 0)) := by
  intro G θ
  have hθ : IsEdgeWeight θ := isEdgeWeight_smoothUnitWeight
  have hθc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ θ p.1 p.2) := by
    have hf : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2)) :=
      (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2))
        (fun x ↦ by positivity)
    exact (hf.comp contDiff_fst).mul (hf.comp contDiff_snd)
  have hρ₀ : IsProbDist (![(3 / 4 : ℝ), 1 / 4]) := by
    rw [isProbDist_iff, Fin.sum_univ_two]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
  obtain ⟨ρ, hsol1, hinit0⟩ := exists_solvesGraphFirstOrder G 1 hθ hρ₀
  obtain ⟨hham, hS0⟩ := discreteHamiltonian_of_graphFirstOrder G hθ.symm hθc1 hsol1
  have hnot_eq : ρ 0 ∉ graphEquilibriumSet G := by
    intro hmem
    rw [graphEquilibriumSet_def] at hmem
    rcases hmem.2 0 1 (by decide : G.Adj 0 1) with heq | hmin
    · rw [hinit0] at heq; norm_num at heq
    · rw [hinit0] at hmin; norm_num at hmin
  refine ⟨ρ, fun t j ↦ 1 * ρ t j, hθ, hθc1, hinit0, hnot_eq, hham, hsol1.prob, hS0, ?_⟩
  exact (prop3_2_repaired G zero_lt_one hθ hθc1 hham hsol1.prob hS0).1

end GlobalExistenceAndNonvacuity

end Papers.arxiv_2203_00142
